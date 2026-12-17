/* -*-c++-*- VirtualPlanetBuilder - Copyright (C) 1998-2009 Robert Osfield
 *
 * This library is open source and may be redistributed and/or modified under
 * the terms of the OpenSceneGraph Public License (OSGPL) version 0.0 or
 * (at your option) any later version.  The full license is in LICENSE file
 * included with this distribution, and on the openscenegraph.org website.
 * 
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * OpenSceneGraph Public License for more details.
*/

#include <vpb/Source>
#include <vpb/Destination>
#include <vpb/DataSet>
#include <vpb/TextureUtils>
#include <vpb/RamerDouglasPeucker>
#include <vpb/CreateCurtainsVisitor>
#include <vpb/CreateConstraintsVisitor>
#include <vpb/SpatialUtils>

#include <cdt/Triangulation.h>

#include <osg/Texture2D>
#include <osg/ShapeDrawable>
#include <osg/Geometry>
#include <osg/MatrixTransform>
#include <osg/Notify>
#include <osg/ImageUtils>
#include <osg/PagedLOD>
#include <osg/GLU>

#include <osgDB/ReadFile>
#include <osgDB/FileNameUtils>

#include <osgUtil/SmoothingVisitor>
#include <osgUtil/Simplifier>

#include <algorithm>
#include <cstdlib>
#include <unordered_map>

using namespace vpb;

#define BATCH_SIZE_FACTOR 0.002
#define BATCH_MAX_DIST_WIDTH_FACTOR 0.1f

#define SHIFT_RASTER_BY_HALF_CELL

// Fine-grained timers live inside the per-sample loops, where reading the clock and hashing the
// timer name cost far more than the work they measure. Set to 1 to profile those loops.
#define VPB_DETAILED_DEBUG_TIMES 0

#if VPB_DETAILED_DEBUG_TIMES
    #define VPB_DETAIL_TIME_DECL(var) osg::Timer_t var = osg::Timer::instance()->tick()
    #define VPB_DETAIL_TIME_RESET(var) var = osg::Timer::instance()->tick()
    #define VPB_DETAIL_TIME_ADD(name, var) //addDebugTime(name, var)
#else
    #define VPB_DETAIL_TIME_DECL(var)
    #define VPB_DETAIL_TIME_RESET(var)
    #define VPB_DETAIL_TIME_ADD(name, var)
#endif

// Debug time measurements (activation commented out in DataSet::_buildDestination)
static std::unordered_map<const char*, double> debugTimes;
static void addDebugTime(const char* name, const osg::Timer_t &startTime)
{
    double ms = osg::Timer::instance()->delta_m(startTime, osg::Timer::instance()->tick());
    std::unordered_map<const char*, double>::const_iterator it = debugTimes.find(name);
    if (it == debugTimes.end()) {
        debugTimes[name] = ms;
    }
    else {
        debugTimes[name] += ms;
    }
}
static struct DebugTimeComparer
{
    bool operator()(const std::pair<std::string, double> &a, const std::pair<std::string, double> &b) const
    {
        return a.second > b.second;
    }
} debugTimeComparer;
static void reportDebugTimes()
{
    std::vector<std::pair<std::string, double> > sortedDebugTimes;
    for (std::unordered_map<const char*, double>::const_iterator it = debugTimes.begin(); it != debugTimes.end(); ++it) {
        sortedDebugTimes.push_back(std::pair<std::string, double>(it->first, it->second));
    }
    std::sort(sortedDebugTimes.begin(), sortedDebugTimes.end(), debugTimeComparer);

    std::cout << std::endl << "TIME CONSUMPTION:" << std::endl;
    for (std::vector<std::pair<std::string, double> >::iterator it = sortedDebugTimes.begin(); it != sortedDebugTimes.end(); ++it) {
        std::cout << it->first << ": " << floor(it->second / 1000.0 + 0.5) << " s" << std::endl;
    }
}

void DestinationTile::reportTimes()
{
    reportDebugTimes();
}


// Clamps a (floored/ceiled) fractional grid index into [0, count - 1]. Negative and NaN values
// map to 0, so the cast to unsigned can never wrap around.
static inline unsigned int clampGridIndex(float index, unsigned int count)
{
    if (count == 0 || !(index > 0.0f))
        return 0;
    if (index >= static_cast<float>(count - 1))
        return count - 1;
    return static_cast<unsigned int>(index);
}

// Spacing between height-field samples as placed by the mesh builder (extent / (count - 1)).
// The height field's own interval is not used, as it is extent / count for raster terrain.
static inline float gridSampleSpacing(float extent, unsigned int count, float fallback)
{
    return count > 1 ? extent / static_cast<float>(count - 1) : fallback;
}

// Nonzero-winding classification of every height-field sample against the tile's constraint
// rings. Neither the rings nor the grid change while the incremental Delaunay loop runs, so
// this is evaluated once per tile and shared by every worst-point pass.
class ConstraintSampleMask
{
public:
    ConstraintSampleMask(
        const osg::HeightField *heightField,
        const osg::BoundingBox &heightFieldBbox,
        const std::vector<std::vector<osg::Vec2> > &constraintRings
    )
        : _numCols(heightField->getNumColumns())
    {
        unsigned int numRows = heightField->getNumRows();
        _mask.assign(static_cast<size_t>(_numCols) * numRows, 0);
        if (constraintRings.empty() || _numCols == 0 || numRows == 0)
            return;

        const float west = heightFieldBbox.xMin();
        const float south = heightFieldBbox.yMin();
        const float east = heightFieldBbox.xMax();
        const float intervalX = gridSampleSpacing(heightFieldBbox.xMax() - west, _numCols, heightField->getXInterval());
        const float intervalY = gridSampleSpacing(heightFieldBbox.yMax() - south, numRows, heightField->getYInterval());
        const float tolerance = (intervalX + intervalY) / 20.0f;
        const float toleranceSquared = tolerance * tolerance;

        std::vector<osg::Vec4> ringBounds;
        std::vector<std::vector<Edge> > ringEdges;
        ringBounds.reserve(constraintRings.size());
        ringEdges.reserve(constraintRings.size());
        for (size_t ri = 0; ri < constraintRings.size(); ++ri) {
            const std::vector<osg::Vec2> &ring = constraintRings[ri];
            float minX = FLT_MAX, minY = FLT_MAX, maxX = -FLT_MAX, maxY = -FLT_MAX;
            std::vector<Edge> edges;
            edges.reserve(ring.size());
            if (!ring.empty()) {
                for (size_t i = 0; i < ring.size(); ++i) {
                    const osg::Vec2 &vtx = ring[i];
                    if (vtx.x() < minX) minX = vtx.x();
                    if (vtx.x() > maxX) maxX = vtx.x();
                    if (vtx.y() < minY) minY = vtx.y();
                    if (vtx.y() > maxY) maxY = vtx.y();
                }
                for (size_t i = 0, j = ring.size() - 1; i < ring.size(); j = i++) {
                    const osg::Vec2 &vi = ring[i];
                    const osg::Vec2 &vj = ring[j];
                    Edge edge;
                    edge.viX = vi.x();
                    edge.viY = vi.y();
                    edge.vjY = vj.y();
                    edge.ex = vj.x() - vi.x();
                    edge.ey = vj.y() - vi.y();
                    edge.minX = std::min(vi.x(), vj.x());
                    edge.maxX = std::max(vi.x(), vj.x());
                    edge.minY = std::min(vi.y(), vj.y());
                    edge.maxY = std::max(vi.y(), vj.y());
                    edge.edgeLength2 = edge.ex * edge.ex + edge.ey * edge.ey;
                    edges.push_back(edge);
                }
            }
            ringBounds.push_back(osg::Vec4(minX, minY, maxX, maxY));
            ringEdges.push_back(edges);
        }

        std::vector<size_t> rowRingIndices;
        rowRingIndices.reserve(constraintRings.size());
        for (unsigned int r = 0; r < numRows; ++r) {
            float y = south + intervalY * r;

            // Only rings whose bbox spans this scanline can contribute, and only the columns
            // they cover need evaluating - everything else has winding zero by construction.
            rowRingIndices.clear();
            float rowMinX = FLT_MAX, rowMaxX = -FLT_MAX;
            for (size_t ri = 0; ri < ringBounds.size(); ++ri) {
                const osg::Vec4 &bounds = ringBounds[ri];
                if (y < bounds[1] || y > bounds[3])
                    continue;
                rowRingIndices.push_back(ri);
                if (bounds[0] < rowMinX) rowMinX = bounds[0];
                if (bounds[2] > rowMaxX) rowMaxX = bounds[2];
            }
            if (rowRingIndices.empty() || rowMaxX < west || rowMinX > east)
                continue;

            unsigned int firstCol = clampGridIndex(floorf((rowMinX - west) / intervalX), _numCols);
            unsigned int lastCol = clampGridIndex(ceilf((rowMaxX - west) / intervalX), _numCols);

            for (unsigned int c = firstCol; c <= lastCol; ++c) {
                float x = west + intervalX * c;

                int winding = 0;
                for (size_t rii = 0; rii < rowRingIndices.size(); ++rii) {
                    size_t ri = rowRingIndices[rii];
                    const osg::Vec4 &bounds = ringBounds[ri];
                    if (x < bounds[0] || x > bounds[2])
                        continue;

                    bool onEdge = false;
                    winding += ringWindingNumber(x, y, ringEdges[ri], tolerance, toleranceSquared, onEdge);
                    if (onEdge) {
                        winding = 1;
                        break;
                    }
                }

                if (winding != 0)
                    _mask[static_cast<size_t>(r) * _numCols + c] = 1;
            }
        }
    }

    inline bool inside(unsigned int col, unsigned int row) const
    {
        return _mask[static_cast<size_t>(row) * _numCols + col] != 0;
    }

private:
    struct Edge
    {
        float viX;
        float viY;
        float vjY;
        float ex;
        float ey;
        float minX;
        float maxX;
        float minY;
        float maxY;
        float edgeLength2;
    };

    static int ringWindingNumber(
        float px, float py, const std::vector<Edge> &edges, float tolerance, float toleranceSquared, bool &onEdge
    )
    {
        onEdge = false;
        int wn = 0;
        for (size_t i = 0; i < edges.size(); ++i) {
            const Edge &edge = edges[i];
            bool straddles = (edge.viY <= py) ? (edge.vjY > py) : (edge.vjY <= py);
            bool nearEdgeBox = px >= edge.minX - tolerance && px <= edge.maxX + tolerance &&
                               py >= edge.minY - tolerance && py <= edge.maxY + tolerance;
            if (!straddles && !nearEdgeBox)
                continue;

            float cross = edge.ex * (py - edge.viY) - edge.ey * (px - edge.viX);

            // A point lying on an edge (within a small tolerance) is considered inside the ring.
            if (nearEdgeBox && cross * cross <= toleranceSquared * edge.edgeLength2) {
                onEdge = true;
                return 0;
            }

            if (straddles) {
                if (edge.viY <= py) {
                    if (cross > 0.0f) ++wn;
                }
                else {
                    if (cross < 0.0f) --wn;
                }
            }
        }

        return wn;
    }

    std::vector<unsigned char> _mask;
    unsigned int _numCols;
};


class WorstPointsFinder
{
public:
    WorstPointsFinder(
        const CDT::Triangulation<float> &triangulation,
        const std::vector<float> &constraintHeights,
        const std::vector<float> &cdtHeights,
        osg::HeightField *heightField,
        const osg::BoundingBox &heightFieldBbox,
        const float &maxError,
        const float &batchSize,
        const float &batchMaxDist2,
        const ConstraintSampleMask &constraintMask
    )
        : _triangulation(triangulation)
        , _constraintHeights(constraintHeights)
        , _cdtHeights(cdtHeights)
        , _heightField(heightField)
        , _heightFieldBbox(heightFieldBbox)
        , _maxError(maxError)
        , _batchSize(batchSize)
        , _batchMaxDist2(batchMaxDist2)
        , _constraintMask(constraintMask)
    {
        //osg::Timer_t startTime = osg::Timer::instance()->tick();

        _heightFieldWest = _heightFieldBbox.xMin();
        _heightFieldSouth = _heightFieldBbox.yMin();
        _heightFieldNumCols = _heightField->getNumColumns();
        _heightFieldNumRows = _heightField->getNumRows();
        _heightFieldWidth = gridSampleSpacing(_heightFieldBbox.xMax() - _heightFieldWest, _heightFieldNumCols, _heightField->getXInterval());
        _heightFieldHeight = gridSampleSpacing(_heightFieldBbox.yMax() - _heightFieldSouth, _heightFieldNumRows, _heightField->getYInterval());
        _tolerance = (_heightFieldWidth + _heightFieldHeight) / 20.0f;

        //addDebugTime("WorstPointsFinder constructor", startTime);
    }

    inline std::map<float, osg::Vec3> getWorstPointPerError()
    {
        VPB_DETAIL_TIME_DECL(startTime);
        std::map<float, osg::Vec3> worstPointsPerError;
        for (CDT::TriangleVec::const_iterator it = _triangulation.triangles.begin(); it != _triangulation.triangles.end(); ++it) {
            VPB_DETAIL_TIME_ADD("getWorstPointPerError: traversal", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            CDT::VertInd i0 = it->vertices[0];
            CDT::VertInd i1 = it->vertices[1];
            CDT::VertInd i2 = it->vertices[2];

            const CDT::V2d<float> &v12d = _triangulation.vertices[i0];
            const CDT::V2d<float> &v22d = _triangulation.vertices[i1];
            const CDT::V2d<float> &v32d = _triangulation.vertices[i2];

            VPB_DETAIL_TIME_ADD("getWorstPointPerError: address CDT", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            osg::Vec3 v1(v12d.x, v12d.y, i0 >= _constraintHeights.size() ? _cdtHeights[i0 - _constraintHeights.size()] : _constraintHeights[i0]);
            osg::Vec3 v2(v22d.x, v22d.y, i1 >= _constraintHeights.size() ? _cdtHeights[i1 - _constraintHeights.size()] : _constraintHeights[i1]);
            osg::Vec3 v3(v32d.x, v32d.y, i2 >= _constraintHeights.size() ? _cdtHeights[i2 - _constraintHeights.size()] : _constraintHeights[i2]);

            VPB_DETAIL_TIME_ADD("getWorstPointPerError: convert to osg", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            osg::BoundingBox bbox;
            bbox.expandBy(v1);
            bbox.expandBy(v2);
            bbox.expandBy(v3);
            bbox._min.set(osg::Vec3(std::max<float>(bbox.xMin(), _heightFieldWest), std::max<float>(bbox.yMin(), _heightFieldSouth), 0.0f));
            bbox._max.set(osg::Vec3(std::min<float>(bbox.xMax(), _heightFieldBbox.xMax()), std::min<float>(bbox.yMax(), _heightFieldBbox.yMax()), 0.0f));

            VPB_DETAIL_TIME_ADD("getWorstPointPerError: create bbox", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            // Triangle lies entirely outside the height field: no samples to test.
            if (_heightFieldNumCols == 0 || _heightFieldNumRows == 0 ||
                !(bbox.xMin() <= bbox.xMax()) || !(bbox.yMin() <= bbox.yMax()))
                continue;

            unsigned int llCol = clampGridIndex(floorf((bbox.xMin() - _heightFieldWest) / _heightFieldWidth), _heightFieldNumCols);
            unsigned int llRow = clampGridIndex(floorf((bbox.yMin() - _heightFieldSouth) / _heightFieldHeight), _heightFieldNumRows);
            unsigned int urCol = clampGridIndex(ceilf((bbox.xMax() - _heightFieldWest) / _heightFieldWidth), _heightFieldNumCols);
            unsigned int urRow = clampGridIndex(ceilf((bbox.yMax() - _heightFieldSouth) / _heightFieldHeight), _heightFieldNumRows);

            VPB_DETAIL_TIME_ADD("getWorstPointPerError: extract col,row bbox", startTime);

            // Traverse triangle bbox in height field
            float v1x = v1.x();
            float v1y = v1.y();
            float v2x = v2.x();
            float v2y = v2.y();
            float v3x = v3.x();
            float v3y = v3.y();

            // Edge and barycentric coefficients, constant for the whole triangle.
            float a1 = v1y - v2y, b1 = v1x - v2x;
            float a2 = v2y - v3y, b2 = v2x - v3x;
            float a3 = v3y - v1y, b3 = v3x - v1x;
            float detT = a2 * (v1x - v3x) + (v3x - v2x) * (v1y - v3y);
            if (detT == 0.0f)
                continue;

            for (unsigned int r = llRow; r <= urRow; ++r) {
                float y = _heightFieldSouth + _heightFieldHeight * r;

                // Row-constant parts of the three edge functions and of the barycentric
                // numerators, hoisted out of the column loop.
                float rowD1 = b1 * (y - v2y);
                float rowD2 = b2 * (y - v3y);
                float rowD3 = b3 * (y - v1y);
                float rowL1 = (v3x - v2x) * (y - v3y);
                float rowL2 = (v1x - v3x) * (y - v3y);

                for (unsigned int c = llCol; c <= urCol; ++c) {
                    VPB_DETAIL_TIME_RESET(startTime);

                    float x = _heightFieldWest + _heightFieldWidth * c;

                    VPB_DETAIL_TIME_ADD("getWorstPointPerError: extract heightfield pos", startTime);
                    VPB_DETAIL_TIME_RESET(startTime);

                    if (x == v1x && y == v1y)
                        continue;
                    if (x == v2x && y == v2y)
                        continue;
                    if (x == v3x && y == v3y)
                        continue;

                    VPB_DETAIL_TIME_ADD("getWorstPointPerError: compare pos with vertices", startTime);
                    VPB_DETAIL_TIME_RESET(startTime);

                    // Within triangle?
                    float d1 = (x - v2x) * a1 - rowD1;
                    float d2 = (x - v3x) * a2 - rowD2;
                    float d3 = (x - v1x) * a3 - rowD3;
                    bool hasNeg = (d1 < 0.0f) || (d2 < 0.0f) || (d3 < 0.0f);
                    bool hasPos = (d1 > 0.0f) || (d2 > 0.0f) || (d3 > 0.0f);
                    if (hasNeg && hasPos) {
                        VPB_DETAIL_TIME_ADD("getWorstPointPerError: withinTriangle", startTime);
                        continue;
                    }

                    osg::Vec2 pos(x, y);

                    VPB_DETAIL_TIME_RESET(startTime);

                    // Within constraint area?
                    bool insideConstraint = _constraintMask.inside(c, r);

                    VPB_DETAIL_TIME_ADD("getWorstPointPerError: withinRing", startTime);
                    VPB_DETAIL_TIME_RESET(startTime);

                    if (insideConstraint)
                        continue;

                    // Interpolate Z 
                    float lambda1 = (a2 * (x - v3x) + rowL1) / detT;
                    float lambda2 = (a3 * (x - v3x) + rowL2) / detT;
                    float lambda3 = 1.0f - lambda1 - lambda2;
                    float z = lambda1 * v1.z() + lambda2 * v2.z() + lambda3 * v3.z();

                    VPB_DETAIL_TIME_ADD("getWorstPointPerError: interpolate Z", startTime);
                    VPB_DETAIL_TIME_RESET(startTime);

                    // Measure error
                    float height = _heightField->getHeight(c, r);
                    float currentError = fabsf(z - height);

                    VPB_DETAIL_TIME_ADD("getWorstPointPerError: extract height and error", startTime);
                    VPB_DETAIL_TIME_RESET(startTime);

                    if (currentError > _maxError && (worstPointsPerError.size() < _batchSize || currentError > worstPointsPerError.begin()->first && !vertexAdded(pos))) {
                        VPB_DETAIL_TIME_ADD("getWorstPointPerError: compare error", startTime);

                        // This error is more than the allowed max error and either we haven't filled the batch yet,
                        // or this error is higher than the current batch lowest error

                        VPB_DETAIL_TIME_RESET(startTime);

                        // Now check that we are not too close to the other batched points (so that neighbors aren't stealing the whole batch)
                        bool tooClose = false;
                        for (std::map<float, osg::Vec3>::iterator it2 = worstPointsPerError.begin(); it2 != worstPointsPerError.end(); ++it2) {
                            if ((osg::Vec2(it2->second.x(), it2->second.y()) - pos).length2() < _batchMaxDist2) {
                                tooClose = true;
                                break;
                            }
                        }
                        if (tooClose)
                            continue;

                        VPB_DETAIL_TIME_ADD("getWorstPointPerError: batch points closeness", startTime);
                        VPB_DETAIL_TIME_RESET(startTime);

                        // We're okay to add the batched point with its error, first remove the best point if batch is full
                        if (worstPointsPerError.size() == _batchSize)
                            worstPointsPerError.erase(worstPointsPerError.begin());

                        VPB_DETAIL_TIME_ADD("getWorstPointPerError: remove best", startTime);
                        VPB_DETAIL_TIME_RESET(startTime);

                        // Now add the point with its error
                        worstPointsPerError[currentError] = osg::Vec3(pos.x(), pos.y(), height);

                        VPB_DETAIL_TIME_ADD("getWorstPointPerError: add point", startTime);
                    }
                    else {
                        VPB_DETAIL_TIME_ADD("getWorstPointPerError: compare error", startTime);
                    }
                }
            }
            VPB_DETAIL_TIME_RESET(startTime);
        }
        VPB_DETAIL_TIME_ADD("getWorstPointPerError: traversal", startTime);

        return worstPointsPerError;
    }

private:
    inline bool vertexAdded(const osg::Vec2 &pos)
    {
        for (std::vector<CDT::V2d<float> >::const_iterator it = _triangulation.vertices.begin(); it != _triangulation.vertices.end(); ++it) {
            if (fabsf(pos.x() - it->x) < _tolerance && fabsf(pos.y() - it->y) < _tolerance)
                return true;
        }
        return false;
    }

private:
    // Referenced, not copied: the finder is a short-lived view onto data owned by the caller.
    const CDT::Triangulation<float> &_triangulation;
    const std::vector<float> &_constraintHeights;
    const std::vector<float> &_cdtHeights;
    osg::HeightField *_heightField;
    osg::BoundingBox _heightFieldBbox;
    float _maxError;
    float _batchSize;
    float _batchMaxDist2;
    const ConstraintSampleMask &_constraintMask;

    float _heightFieldWidth;
    float _heightFieldHeight;
    float _heightFieldWest;
    float _heightFieldSouth;
    unsigned int _heightFieldNumCols;
    unsigned int _heightFieldNumRows;
    float _tolerance;
};


/////////////////////////////////////////////////////////////////////////////////////////
//
//
//  DestinationVisitor
//
void DestinationVisitor::traverse(CompositeDestination& cd)
{
    for(CompositeDestination::ChildList::iterator citr = cd._children.begin();
        citr != cd._children.end();
        ++citr)
    {
        (*citr)->accept(*this);
    }
    
    for(CompositeDestination::TileList::iterator titr = cd._tiles.begin();
        titr != cd._tiles.end();
        ++titr)
    {
        (*titr)->accept(*this);
    }
}

void DestinationVisitor::apply(CompositeDestination& cd)
{
    traverse(cd);
}

void DestinationVisitor::apply(DestinationTile& dt)
{
}

/////////////////////////////////////////////////////////////////////////////////////////
//
//
//  DestinationTile
//

DestinationTile::DestinationTile():
    _dataSet(0),
    _level(0),
    _tileX(0),
    _tileY(0),
    _maxSourceLevel(0),
    _terrain_maxNumColumns(1024),
    _terrain_maxNumRows(1024),
    _terrain_maxSourceResolutionX(0.0),
    _terrain_maxSourceResolutionY(0.0),
    _complete(false),
    _defaultTextureResolution(0.0),
    _flat(false)
{
    for(int i=0;i<NUMBER_OF_POSITIONS;++i)
    {
        _neighbour[i]=0;
        _equalized[i]=false;
    }
}

const vpb::ImageOptions* DestinationTile::getImageOptions(unsigned int layerNum) const
{
    return _dataSet->getValidLayerImageOptions(layerNum);
}

GLenum DestinationTile::getPixelFormat(unsigned int layerNum) const
{
    ImageOptions::TextureType textureType = getImageOptions(layerNum)->getTextureType();    
    return (textureType==ImageOptions::COMPRESSED_RGBA_TEXTURE||
            textureType==ImageOptions::RGBA ||
            textureType==ImageOptions::RGBA_16 ||
            textureType==ImageOptions::RGBA_S3TC_DXT1 ||
            textureType==ImageOptions::RGBA_S3TC_DXT3 ||
            textureType==ImageOptions::RGBA_S3TC_DXT5 ||
            textureType==ImageOptions::RGBA32F) ? GL_RGBA : GL_RGB;        
}

GLenum DestinationTile::getPixelType(unsigned int layerNum) const
{
    ImageOptions::TextureType textureType = getImageOptions(layerNum)->getTextureType();
    return (textureType==ImageOptions::RGBA32F||
            textureType==ImageOptions::RGB32F ? GL_FLOAT : GL_UNSIGNED_BYTE);
}

void DestinationTile::requiresDivision(float resolutionSensitivityScale, bool& needToDivideX, bool& needToDivideY)
{
    for(unsigned int layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
        ImageSet& imageSet = getImageSet(layerNum);
        for(ImageSet::LayerSetImageDataMap::iterator itr = imageSet._layerSetImageDataMap.begin();
            itr != imageSet._layerSetImageDataMap.end();
            ++itr)
        {
            ImageData& imageData = itr->second;
            unsigned int texture_numColumns;
            unsigned int texture_numRows;
            double texture_dx;
            double texture_dy;
            if (computeImageResolution(layerNum, itr->first, texture_numColumns,texture_numRows,texture_dx,texture_dy))
            {
                if (texture_dx*resolutionSensitivityScale > imageData._image_maxSourceResolutionX) needToDivideX = true;
                if (texture_dy*resolutionSensitivityScale > imageData._image_maxSourceResolutionY) needToDivideY = true;
            }
        }
    }

    unsigned int dem_numColumns;
    unsigned int dem_numRows;
    double dem_dx;
    double dem_dy;
    if (computeTerrainResolution(dem_numColumns,dem_numRows,dem_dx,dem_dy))
    {
        if (dem_dx*resolutionSensitivityScale > _terrain_maxSourceResolutionX) needToDivideX = true;
        if (dem_dy*resolutionSensitivityScale > _terrain_maxSourceResolutionY) needToDivideY = true;
    }

}

void DestinationTile::computeMaximumSourceResolution(Source* source)
{
    if (!source || source->getMaxLevel()<_level)
    {
        // skip the contribution of this source since this destination tile exceeds its contribution level.
        return;
    }

    SourceData* data = source->getSourceData();
    if (data && (source->getType()==Source::IMAGE || source->getType()==Source::HEIGHT_FIELD))
    {

        SpatialProperties sp = data->computeSpatialProperties(_cs.get());

        if (!sp._extents.intersects(_extents))
        {
            // skip this source since it doesn't overlap this tile.
            return;
        }


        if (sp._numValuesX!=0 && sp._numValuesY!=0)
        {
            _maxSourceLevel = osg::maximum(source->getMaxLevel(),_maxSourceLevel);

            double sourceResolutionX;
            double sourceResolutionY;
            // set up properly for vector and raster (previously always raster)
            if (sp._dataType == SpatialProperties::VECTOR)
            {
                sourceResolutionX = (sp._extents.xMax()-sp._extents.xMin())/(double)(sp._numValuesX-1);
                sourceResolutionY = (sp._extents.yMax() - sp._extents.yMin()) / (double)(sp._numValuesY - 1);
            }
            else    // if (sp._dataType == SpatialProperties::RASTER)
            {
                sourceResolutionX = (sp._extents.xMax() - sp._extents.xMin()) / (double)sp._numValuesX;
                sourceResolutionY = (sp._extents.yMax() - sp._extents.yMin()) / (double)sp._numValuesY;
            }

            std::string sourceSetName;
            if (_dataSet->isOptionalLayerSet(source->getSetName()))
            {
                sourceSetName = source->getSetName();
            }

            switch(source->getType())
            {
                case(Source::IMAGE):
                {
                    ImageData& imageData = getImageData(source->getLayer(), sourceSetName);
                    if (imageData._image_maxSourceResolutionX==0.0) imageData._image_maxSourceResolutionX=sourceResolutionX;
                    else imageData._image_maxSourceResolutionX=osg::minimum(imageData._image_maxSourceResolutionX,sourceResolutionX);
                    if (imageData._image_maxSourceResolutionY==0.0) imageData._image_maxSourceResolutionY=sourceResolutionY;
                    else imageData._image_maxSourceResolutionY=osg::minimum(imageData._image_maxSourceResolutionY,sourceResolutionY);
                    break;
                }
                case(Source::HEIGHT_FIELD):
                    if (_terrain_maxSourceResolutionX==0.0) _terrain_maxSourceResolutionX=sourceResolutionX;
                    else _terrain_maxSourceResolutionX=osg::minimum(_terrain_maxSourceResolutionX,sourceResolutionX);
                    if (_terrain_maxSourceResolutionY==0.0) _terrain_maxSourceResolutionY=sourceResolutionY;
                    else _terrain_maxSourceResolutionY=osg::minimum(_terrain_maxSourceResolutionY,sourceResolutionY);
                    break;
                default:
                    break;
            }
        }
    }
}

void DestinationTile::computeMaximumSourceResolution(CompositeSource* sourceGraph)
{
    for(CompositeSource::source_iterator itr(sourceGraph);itr.valid();++itr)
    {
        Source* source = itr->get();
        computeMaximumSourceResolution(source);
    }
}

void DestinationTile::computeMaximumSourceResolution()
{
    for(Sources::iterator itr = _sources.begin();
        itr != _sources.end();
        ++itr)
    {
        computeMaximumSourceResolution(itr->get());
    }
}

bool DestinationTile::computeImageResolution(unsigned int layer, const std::string& setname, unsigned int& numColumns, unsigned int& numRows, double& resX, double& resY)
{
    bool result = false;
    ImageData& imageData = getImageData(layer,setname);

    if (imageData._image_maxSourceResolutionX!=0.0 && imageData._image_maxSourceResolutionY!=0.0f &&
        _dataSet->getLayerMaximumTileImageSize(layer)!=0)
    {
        // set up properly for vector and raster (previously always vector)
        // assume raster if _dataType not set (default for Destination Tile)
        unsigned int numColumnsAtFullRes;
        unsigned int numRowsAtFullRes;
        if (_dataType == SpatialProperties::VECTOR)
        {
            numColumnsAtFullRes = 1+(unsigned int)ceil((_extents.xMax()-_extents.xMin())/imageData._image_maxSourceResolutionX);
            numRowsAtFullRes = 1 + (unsigned int)ceil((_extents.yMax() - _extents.yMin()) / imageData._image_maxSourceResolutionY);
        }
        else    // if (_dataType == SpatialProperties::RASTER)
        {
            numColumnsAtFullRes = (unsigned int)ceil((_extents.xMax() - _extents.xMin()) / imageData._image_maxSourceResolutionX);
            numRowsAtFullRes = (unsigned int)ceil((_extents.yMax() - _extents.yMin()) / imageData._image_maxSourceResolutionY);
        }

        unsigned int numColumnsRequired = osg::minimum(_dataSet->getLayerMaximumTileImageSize(layer),numColumnsAtFullRes);
        unsigned int numRowsRequired    = osg::minimum(_dataSet->getLayerMaximumTileImageSize(layer),numRowsAtFullRes);


        if (getImageOptions(layer)->getPowerOfTwoImages())
        {
            // use a minimum image size of 4x4 to avoid mipmap generation problems in OpenGL at sizes at 2x2.
            numColumns = 4;
            numRows = 4;

            // round to nearest power of two above or equal to the required resolution
            while (numColumns<numColumnsRequired) numColumns *= 2;
            while (numRows<numRowsRequired) numRows *= 2;
        }
        else
        {
            numColumns = osg::maximum(4u, numColumnsRequired);
            numRows = osg::maximum(4u, numRowsRequired);
            
            if (getImageOptions(layer)->getDestinationImageExtension()==".dds")
            {
                // when doing compressed textures make sure that it's an multiple of four
                if ((numColumns % 4)!=0) numColumns = ((numColumns>>2)<<2)+4;
                if ((numRows % 4)!=0) numRows = ((numRows>>2)<<2)+4;
            }
            
            log(osg::NOTICE,"numColumnsAtFullRes = %i\tnumColumns = %i",numColumnsRequired,numColumns);
            log(osg::NOTICE,"numRowsAtFullRes = %i\tnumRows = %i",numRowsRequired,numRows);
        }
        
        // set up properly for vector and raster (previously always vector)
        // assume raster if _dataType not set (default for Destination Tile)
        if (_dataType == SpatialProperties::VECTOR)
        {
            resX = (_extents.xMax()-_extents.xMin())/(double)(numColumns-1);
            resY = (_extents.yMax()-_extents.yMin())/(double)(numRows-1);
        }
        else    // if (_dataType == SpatialProperties::RASTER)
        {
            resX = (_extents.xMax()-_extents.xMin())/(double)numColumns;
            resY = (_extents.yMax()-_extents.yMin())/(double)numRows;
        }
        result = true;
    }
    return result;
}

bool DestinationTile::computeTerrainResolution(unsigned int& numColumns, unsigned int& numRows, double& resX, double& resY)
{
    if (_terrain_maxSourceResolutionX!=0.0 && _terrain_maxSourceResolutionY!=0.0f &&
        _terrain_maxNumColumns!=0 && _terrain_maxNumRows!=0)
    {
        // set up properly for vector and raster (previously always vector)
        // assume vector if _dataType not set (default for Destination Tile)
        unsigned int numColumnsAtFullRes;
        unsigned int numRowsAtFullRes;
        if (_dataType == SpatialProperties::RASTER)
        {
            numColumnsAtFullRes = (unsigned int)ceilf((_extents.xMax()-_extents.xMin())/_terrain_maxSourceResolutionX);
            numRowsAtFullRes = (unsigned int)ceilf((_extents.yMax()-_extents.yMin())/_terrain_maxSourceResolutionY);
        }
        else    // if (_dataType == SpatialProperties::VECTOR)
        {
            numColumnsAtFullRes = 1+(unsigned int)ceilf((_extents.xMax()-_extents.xMin())/_terrain_maxSourceResolutionX);
            numRowsAtFullRes = 1+(unsigned int)ceilf((_extents.yMax()-_extents.yMin())/_terrain_maxSourceResolutionY);
        }

        numColumns = osg::minimum(_terrain_maxNumColumns,numColumnsAtFullRes);
        numRows    = osg::minimum(_terrain_maxNumRows,numRowsAtFullRes);

        // set up properly for vector and raster (previously always vector)
        // assume vector if _dataType not set (default for Destination Tile)
        if (_dataType == SpatialProperties::RASTER)
        {
            resX = (_extents.xMax()-_extents.xMin())/(double)(numColumns);
            resY = (_extents.yMax()-_extents.yMin())/(double)(numRows);
        }
        else    // if (_dataType == SpatialProperties::VECTOR)
        {
            resX = (_extents.xMax()-_extents.xMin())/(double)(numColumns-1);
            resY = (_extents.yMax()-_extents.yMin())/(double)(numRows-1);
        }
        
        return true;
    }
    return false;
}


void DestinationTile::allocate()
{
    unsigned int texture_numColumns, texture_numRows;
    double texture_dx, texture_dy;
    for(unsigned int layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
        ImageSet& imageSet = getImageSet(layerNum);
        for(ImageSet::LayerSetImageDataMap::iterator itr = imageSet._layerSetImageDataMap.begin();
            itr != imageSet._layerSetImageDataMap.end();
            ++itr)
        {
            const std::string& setName = itr->first;
            if (computeImageResolution(layerNum, setName, 
                                       texture_numColumns,texture_numRows,texture_dx,texture_dy))
            {

                ImageData& imageData = itr->second;
                imageData._imageDestination = new DestinationData(_dataSet);
                imageData._imageDestination->_cs = _cs;
                imageData._imageDestination->_extents = _extents;
                imageData._imageDestination->_geoTransform.set(texture_dx,      0.0,               0.0,0.0,
                                            0.0,             -texture_dy,       0.0,0.0,
                                            0.0,             0.0,               1.0,1.0,
                                            _extents.xMin(), _extents.yMax(),   0.0,1.0);


                imageData._imageDestination->_image = new osg::Image;

                osg::Image::WriteHint writeHint = osg::Image::NO_PREFERENCE;
                std::string imageName = _name;
                
                if (layerNum>0)
                {
                    imageName += "_l";
                    imageName += char('0'+layerNum);
                }
                
                if (!setName.empty())
                {
                    switch(_dataSet->getOptionalImageLayerOutputPolicy())
                    {
                        case(BuildOptions::INLINE):
                            imageName += "_";
                            imageName += setName;                            
                            writeHint = osg::Image::EXTERNAL_FILE;
                            break;
                        case(BuildOptions::EXTERNAL_LOCAL_DIRECTORY):
                            imageName += "_";
                            imageName += setName;
                            writeHint = osg::Image::EXTERNAL_FILE;
                            break;
                        case(BuildOptions::EXTERNAL_SET_DIRECTORY):                            
                            imageName = _parent->getRelativePathForExternalSet(setName) + imageName;
                            writeHint = osg::Image::EXTERNAL_FILE;
                            break;
                    }
                }
                
                imageName += getImageOptions(layerNum)->getDestinationImageExtension();

                _dataSet->log(osg::NOTICE,"imageName = %s",imageName.c_str());

                imageData._imageDestination->_image->setFileName(imageName.c_str());
                imageData._imageDestination->_image->setWriteHint(writeHint);
                imageData._imageDestination->_image->allocateImage(texture_numColumns, texture_numRows, 1, getPixelFormat(layerNum), getPixelType(layerNum));

                if (_defaultTexture.valid()) {
                    // Initialize with repeated default image
                    osg::ref_ptr<osg::Image> defaultImage = _defaultTexture->getImage();
                    osg::ref_ptr<osg::Image> scaledDefaultImage;
                    double defaultScale = _defaultTextureResolution / texture_dx;
                    if (defaultScale != 1.0) {
                        scaledDefaultImage = dynamic_cast<osg::Image *>(defaultImage->clone(osg::CopyOp::DEEP_COPY_ALL));
                        scaledDefaultImage->scaleImage(int(defaultImage->s() * defaultScale + 0.5), int(defaultImage->t() * defaultScale + 0.5), 1);
                    }
                    else {
                        scaledDefaultImage = defaultImage;
                    }

                    double extentWidth = _extents.xMax() - _extents.xMin();
                    double extentHeight = _extents.yMax() - _extents.yMin();
                    double defaultWidth = defaultImage->s() * _defaultTextureResolution;
                    double defaultHeight = defaultImage->t() * _defaultTextureResolution;
                    int numRepetitionsX = int(ceil(extentWidth / defaultWidth));
                    int numRepetitionsY = int(ceil(extentHeight / defaultHeight));

                    osg::PixelStorageModes psm;
                    psm.pack_alignment = imageData._imageDestination->_image->getPacking();
                    psm.pack_row_length = imageData._imageDestination->_image->s();
                    psm.unpack_alignment = scaledDefaultImage->getPacking();
                    psm.unpack_row_length = scaledDefaultImage->s();
                    GLenum pixelFormat = imageData._imageDestination->_image->getPixelFormat();

                    // Size in pixels of first default image after being virtually repeated from the origin
                    int firstWidth = int((defaultWidth - fmod(_extents.xMin(), defaultWidth)) / texture_dx + 0.5);
                    int firstHeight = int((defaultHeight - fmod(_extents.yMin(), defaultHeight)) / texture_dy + 0.5);
                    int lastWidth = int((0 + fmod(_extents.xMax(), defaultWidth)) / texture_dx + 0.5);
                    int lastHeight = int((0 + fmod(_extents.yMax(), defaultHeight)) / texture_dy + 0.5);

                    if (firstWidth < scaledDefaultImage->s())
                        ++numRepetitionsX;
                    if (firstHeight < scaledDefaultImage->t())
                        ++numRepetitionsY;

                    unsigned int targetTOffset = 0;
                    for (int y = 0; y < numRepetitionsY; ++y) {
                        if (targetTOffset >= static_cast<unsigned int>(imageData._imageDestination->_image->t()))
                            continue;
                        unsigned int targetSOffset = 0;
                        unsigned int sourceTOffset = (y == 0 ? std::max<int>(scaledDefaultImage->t() - firstHeight, 0) : 0);
                        GLsizei clonedHeight = (y == 0 ? firstHeight : (y == numRepetitionsY - 1 ? lastHeight : scaledDefaultImage->t()));
                        clonedHeight = std::min<unsigned int>(clonedHeight, imageData._imageDestination->_image->t() - targetTOffset);

                        for (int x = 0; x < numRepetitionsX; ++x) {
                            if (targetSOffset >= static_cast<unsigned int>(imageData._imageDestination->_image->s()))
                                continue;
                            unsigned int sourceSOffset = (x == 0 ? std::max<int>(scaledDefaultImage->s() - firstWidth, 0) : 0);

                            unsigned char *sourceData = scaledDefaultImage->data(sourceSOffset, sourceTOffset, 0);
                            unsigned char *destinationData = imageData._imageDestination->_image->data(targetSOffset, targetTOffset, 0);
                            GLsizei clonedWidth = (x == 0 ? firstWidth : (x == numRepetitionsX - 1 ? lastWidth : scaledDefaultImage->s()));
                            clonedWidth = std::min<unsigned int>(clonedWidth, imageData._imageDestination->_image->s() - targetSOffset);

                            osg::gluScaleImage(&psm, pixelFormat,
                                clonedWidth, clonedHeight, scaledDefaultImage->getDataType(), sourceData,
                                clonedWidth, clonedHeight, imageData._imageDestination->_image->getDataType(), destinationData
                            );

                            targetSOffset += (x == 0 ? firstWidth : scaledDefaultImage->s());
                        }
                        targetTOffset += (y == 0 ? firstHeight : scaledDefaultImage->t());
                    }
                }
                else {
                    // No default image, initialize with black
                    unsigned char* data = imageData._imageDestination->_image->data();
                    unsigned int totalSize = imageData._imageDestination->_image->getTotalSizeInBytesIncludingMipmaps();
                    for (unsigned int i = 0; i < totalSize; ++i)
                    {
                        *(data++) = 0;
                    }
                }
            }
        }
    }

    unsigned int dem_numColumns, dem_numRows;
    double dem_dx, dem_dy;
    if (computeTerrainResolution(dem_numColumns,dem_numRows,dem_dx,dem_dy))
    {
        _terrain = new DestinationData(_dataSet);
        _terrain->_cs = _cs;
        _terrain->_extents = _extents;
        _terrain->_geoTransform.set(dem_dx,          0.0,               0.0,0.0,
                                    0.0,             -dem_dy,           0.0,0.0,
                                    0.0,             0.0,               1.0,1.0,
                                    _extents.xMin(), _extents.yMax(),   0.0,1.0);
        _terrain->_heightField = new osg::HeightField;
        _terrain->_heightField->allocate(dem_numColumns,dem_numRows);
        
        // Save size for any flat raster created, to avoid default 8x8, to avoid t-vertices
        _terrain->_dataSet->_flatNumCols = dem_numColumns;
        _terrain->_dataSet->_flatNumRows = dem_numRows;

        _terrain->_heightField->setOrigin(osg::Vec3(_extents.xMin(),_extents.yMin(),0.0f));
        _terrain->_heightField->setXInterval(dem_dx);
        _terrain->_heightField->setYInterval(dem_dy);

        //float xMax = _terrain->_heightField->getOrigin().x()+_terrain->_heightField->getXInterval()*(float)(dem_numColumns-1);
        //log(osg::INFO, "ErrorX = %f",xMax-_extents.xMax());

        //float yMax = _terrain->_heightField->getOrigin().y()+_terrain->_heightField->getYInterval()*(float)(dem_numRows-1);
        //log(osg::INFO, "ErrorY = "<<yMax-_extents.yMax());

    }

}

void DestinationTile::computeNeighboursFromQuadMap()
{
    if (_dataSet)
    {
        setNeighbours(_dataSet->getTile(_level,_tileX-1,_tileY),_dataSet->getTile(_level,_tileX-1,_tileY-1),
                      _dataSet->getTile(_level,_tileX,_tileY-1),_dataSet->getTile(_level,_tileX+1,_tileY-1),
                      _dataSet->getTile(_level,_tileX+1,_tileY),_dataSet->getTile(_level,_tileX+1,_tileY+1),
                      _dataSet->getTile(_level,_tileX,_tileY+1),_dataSet->getTile(_level,_tileX-1,_tileY+1));
    }
}

void DestinationTile::setNeighbours(DestinationTile* left, DestinationTile* left_below,
                                    DestinationTile* below, DestinationTile* below_right,
                                    DestinationTile* right, DestinationTile* right_above,
                                    DestinationTile* above, DestinationTile* above_left)
{
    _neighbour[LEFT] = left;
    _neighbour[LEFT_BELOW] = left_below;
    _neighbour[BELOW] = below;
    _neighbour[BELOW_RIGHT] = below_right;
    _neighbour[RIGHT] = right;
    _neighbour[RIGHT_ABOVE] = right_above;
    _neighbour[ABOVE] = above;
    _neighbour[ABOVE_LEFT] = above_left;
    
    
//     log(osg::INFO,"LEFT="<<_neighbour[LEFT]);
//     log(osg::INFO,"LEFT_BELOW="<<_neighbour[LEFT_BELOW]);
//     log(osg::INFO,"BELOW="<<_neighbour[BELOW]);
//     log(osg::INFO,"BELOW_RIGHT="<<_neighbour[BELOW_RIGHT]);
//     log(osg::INFO,"RIGHT="<<_neighbour[RIGHT]);
//     log(osg::INFO,"RIGHT_ABOVE="<<_neighbour[RIGHT_ABOVE]);
//     log(osg::INFO,"ABOVE="<<_neighbour[ABOVE]);
//     log(osg::INFO,"ABOVE_LEFT="<<_neighbour[ABOVE_LEFT]);
    
    for(int i=0;i<NUMBER_OF_POSITIONS;++i)
    {
        _equalized[i]=false;
    }
}

void DestinationTile::checkNeighbouringTiles()
{
    for(int i=0;i<NUMBER_OF_POSITIONS;++i)
    {
        if (_neighbour[i] && _neighbour[i]->_neighbour[(i+4)%NUMBER_OF_POSITIONS]!=this)
        {
            log(osg::INFO,"Error:: Tile %d's _neighbour[%d] does not point back to it.",this,i);
        }
    }
}

void DestinationTile::allocateEdgeNormals()
{
    osg::HeightField* hf = _terrain->_heightField.get();
    if (!hf) return;
    
}


void DestinationTile::equalizeCorner(Position position)
{
    // don't need to equalize if already done.
    if (_equalized[position]) return;

    typedef std::pair<DestinationTile*,Position> TileCornerPair;
    typedef std::vector<TileCornerPair> TileCornerList;

    TileCornerList cornersToProcess;
    DestinationTile* tile=0;

    cornersToProcess.push_back(TileCornerPair(this,position));
    
    tile = _neighbour[(position-1)%NUMBER_OF_POSITIONS];
    if (tile) cornersToProcess.push_back(TileCornerPair(tile,(Position)((position+2)%NUMBER_OF_POSITIONS)));
    
    tile = _neighbour[(position)%NUMBER_OF_POSITIONS];
    if (tile) cornersToProcess.push_back(TileCornerPair(tile,(Position)((position+4)%NUMBER_OF_POSITIONS)));

    tile = _neighbour[(position+1)%NUMBER_OF_POSITIONS];
    if (tile) cornersToProcess.push_back(TileCornerPair(tile,(Position)((position+6)%NUMBER_OF_POSITIONS)));

    // make all these tiles as equalised upfront before we return.
    TileCornerList::iterator itr;
    for(itr=cornersToProcess.begin();
        itr!=cornersToProcess.end();
        ++itr)
    {
        TileCornerPair& tcp = *itr;
        tcp.first->_equalized[tcp.second] = true;
    }

    // if there is only one valid corner to process then there is nothing to equalize against so return.
    if (cornersToProcess.size()==1) return;
    

    for(unsigned int layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
    
        typedef std::pair<osg::Image*,Position> ImageCornerPair;
        typedef std::vector<ImageCornerPair> ImageCornerList;

        ImageCornerList imagesToProcess;

        for(itr=cornersToProcess.begin();
            itr!=cornersToProcess.end();
            ++itr)
        {
            TileCornerPair& tcp = *itr;
            if (layerNum<tcp.first->getNumLayers())
            {
                ImageSet& imageSet = tcp.first->getImageSet(layerNum);
                for(ImageSet::LayerSetImageDataMap::iterator itr = imageSet._layerSetImageDataMap.begin();
                    itr != imageSet._layerSetImageDataMap.end();
                    ++itr)
                {
                    ImageData& imageData = itr->second;
                    if (imageData._imageDestination.valid() && imageData._imageDestination->_image.valid())
                    {
                        imagesToProcess.push_back(ImageCornerPair(imageData._imageDestination->_image.get(),tcp.second));
                    }
                }
            }
        }

        if (imagesToProcess.size()>1)
        {
            int red = 0;
            int green = 0;
            int blue = 0;
            // accumulate colours.
            ImageCornerList::iterator iitr;
            for(iitr=imagesToProcess.begin();
                iitr!=imagesToProcess.end();
                ++iitr)
            {
                ImageCornerPair& icp = *iitr;
                unsigned char* data=0;
                switch(icp.second)
                {
                case LEFT_BELOW:
                    data = icp.first->data(0,0);
                    break;
                case BELOW_RIGHT:
                    data = icp.first->data(icp.first->s()-1,0);
                    break;
                case RIGHT_ABOVE:
                    data = icp.first->data(icp.first->s()-1,icp.first->t()-1);
                    break;
                case ABOVE_LEFT:
                    data = icp.first->data(0,icp.first->t()-1);
                    break;
                default :
                    break;
                }
                red += *(data++);
                green += *(data++);
                blue += *(data);
            }

            // divide them.
            red /= imagesToProcess.size();
            green /= imagesToProcess.size();
            blue /= imagesToProcess.size();
            
            // apply colour to corners.
            for(iitr=imagesToProcess.begin();
                iitr!=imagesToProcess.end();
                ++iitr)
            {
                ImageCornerPair& icp = *iitr;
                unsigned char* data=0;
                switch(icp.second)
                {
                case LEFT_BELOW:
                    data = icp.first->data(0,0);
                    break;
                case BELOW_RIGHT:
                    data = icp.first->data(icp.first->s()-1,0);
                    break;
                case RIGHT_ABOVE:
                    data = icp.first->data(icp.first->s()-1,icp.first->t()-1);
                    break;
                case ABOVE_LEFT:
                    data = icp.first->data(0,icp.first->t()-1);
                    break;
                default :
                    break;
                }
                *(data++) = red;
                *(data++) = green;
                *(data) = blue;
            }

        }
    }
    
    typedef std::pair<osg::HeightField*,TileCornerPair> HeightFieldCornerPair;
    typedef std::vector<HeightFieldCornerPair> HeightFieldCornerList;
    HeightFieldCornerList heightFieldsToProcess;
    
    for(itr=cornersToProcess.begin();
        itr!=cornersToProcess.end();
        ++itr)
    {
        TileCornerPair& tcp = *itr;
        if (tcp.first->_terrain.valid() && tcp.first->_terrain->_heightField.valid())
        {
            heightFieldsToProcess.push_back(HeightFieldCornerPair(tcp.first->_terrain->_heightField.get(),tcp));
        }
    }


    if (heightFieldsToProcess.size()>1)
    {
        float height = 0;
        osg::Vec2 heightDelta;
        // accumulate heights & normals
        HeightFieldCornerList::iterator hitr;
        for(hitr=heightFieldsToProcess.begin();
            hitr!=heightFieldsToProcess.end();
            ++hitr)
        {
            HeightFieldCornerPair& hfcp = *hitr;
            switch(hfcp.second.second)
            {
            case LEFT_BELOW:
                height += hfcp.first->getHeight(0,0);
                //heightDelta += hfcp.first->getHeightDelta(0,0);
                heightDelta += getSmoothHeightDelta(hfcp.first, 0, 0);
                break;
            case BELOW_RIGHT:
                height += hfcp.first->getHeight(hfcp.first->getNumColumns()-1,0);
                //heightDelta += hfcp.first->getHeightDelta(hfcp.first->getNumColumns()-1,0);
                heightDelta += getSmoothHeightDelta(hfcp.first, hfcp.first->getNumColumns() - 1, 0);
                break;
            case RIGHT_ABOVE:
                height += hfcp.first->getHeight(hfcp.first->getNumColumns()-1,hfcp.first->getNumRows()-1);
                //heightDelta += hfcp.first->getHeightDelta(hfcp.first->getNumColumns()-1,hfcp.first->getNumRows()-1);
                heightDelta += getSmoothHeightDelta(hfcp.first, hfcp.first->getNumColumns() - 1, hfcp.first->getNumRows() - 1);
                break;
            case ABOVE_LEFT:
                height += hfcp.first->getHeight(0,hfcp.first->getNumRows()-1);
                //heightDelta += hfcp.first->getHeightDelta(0,hfcp.first->getNumRows()-1);
                heightDelta += getSmoothHeightDelta(hfcp.first, 0, hfcp.first->getNumRows() - 1);
                break;
            default :
                break;
            }
        }
        
        // divide them.
        height /= heightFieldsToProcess.size();
        heightDelta /= heightFieldsToProcess.size();


        // apply height and normals to corners.
        for(hitr=heightFieldsToProcess.begin();
            hitr!=heightFieldsToProcess.end();
            ++hitr)
        {
            HeightFieldCornerPair& hfcp = *hitr;
            TileCornerPair& tcp = hfcp.second;
            switch(tcp.second)
            {
            case LEFT_BELOW:
                hfcp.first->setHeight(0,0,height);
                break;
            case BELOW_RIGHT:
                hfcp.first->setHeight(hfcp.first->getNumColumns()-1,0,height);
                break;
            case RIGHT_ABOVE:
                hfcp.first->setHeight(hfcp.first->getNumColumns()-1,hfcp.first->getNumRows()-1,height);
                break;
            case ABOVE_LEFT:
                hfcp.first->setHeight(0,hfcp.first->getNumRows()-1,height);
                break;
            default :
                break;
            }
            tcp.first->_heightDeltas[tcp.second].clear();
            tcp.first->_heightDeltas[tcp.second].push_back(heightDelta);
        }
    }

}

const char* edgeString(DestinationTile::Position position)
{
    switch(position)
    {
        case DestinationTile::LEFT: return "left";
        case DestinationTile::BELOW: return "below";
        case DestinationTile::RIGHT: return "right";
        case DestinationTile::ABOVE: return "above";
        default : return "<not an edge>";
    }
}

void DestinationTile::setTileComplete(bool complete)
{
    _complete = complete;
    log(osg::INFO,"setTileComplete(%d) for %d\t%d%d",complete,_level,_tileX,_tileY);
}

void DestinationTile::equalizeEdge(Position position)
{
    // don't need to equalize if already done.
    if (_equalized[position]) return;

    DestinationTile* tile2 = _neighbour[position];
    Position position2 = (Position)((position+4)%NUMBER_OF_POSITIONS);

    _equalized[position] = true;
    
    // no neighbour of this edge so nothing to equalize.
    if (!tile2) return;
    
    tile2->_equalized[position2]=true;
    
    for(unsigned int layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
        ImageSet& imageSet = getImageSet(layerNum);
        for(ImageSet::LayerSetImageDataMap::iterator itr = imageSet._layerSetImageDataMap.begin();
            itr != imageSet._layerSetImageDataMap.end();
            ++itr)
        {
            ImageData& imageData1 = itr->second;
            ImageData& imageData2 = tile2->getImageData(layerNum, itr->first);
    
            // do we have a image to equalize?
            if (!imageData1._imageDestination.valid()) continue;

            // does the neighbouring tile have an image to equalize?
            if (layerNum>=tile2->getNumLayers()) continue;
            if (!(imageData2._imageDestination.valid())) continue;

            osg::Image* image1 = imageData1._imageDestination->_image.get();
            osg::Image* image2 = imageData2._imageDestination->_image.get();

            //log(osg::INFO,"Equalizing edge "<<edgeString(position)<<" of \t"<<_level<<"\t"<<_tileX<<"\t"<<_tileY
            //         <<"  neighbour "<<tile2->_level<<"\t"<<tile2->_tileX<<"\t"<<tile2->_tileY);


        //   if (_tileY==0) return;

            if (image1 && image2 && 
                image1->getPixelFormat()==image2->getPixelFormat() &&
                image1->getDataType()==image2->getDataType() &&
                image1->getPixelFormat()==GL_RGB &&
                image1->getDataType()==GL_UNSIGNED_BYTE)
            {

                //log(osg::INFO,"   Equalizing image1= "<<image1<<                         " with image2 = "<<image2);
                //log(osg::INFO,"              data1 = 0x"<<std::hex<<(int)image1->data()<<" with data2  = 0x"<<(int)image2->data());

                unsigned char* data1 = 0;
                unsigned char* data2 = 0;
                unsigned int delta1 = 0;
                unsigned int delta2 = 0;
                int num = 0;

                switch(position)
                {
                case LEFT:
                    data1 = image1->data(0,1); // LEFT hand side
                    delta1 = image1->getRowSizeInBytes();
                    data2 = image2->data(image2->s()-1,1); // RIGHT hand side
                    delta2 = image2->getRowSizeInBytes();
                    num = (image1->t()==image2->t())?image2->t()-2:0; // note miss out corners.
                    //log(osg::INFO,"       left "<<num);
                    break;
                case BELOW:
                    data1 = image1->data(1,0); // BELOW hand side
                    delta1 = 3;
                    data2 = image2->data(1,image2->t()-1); // ABOVE hand side
                    delta2 = 3;
                    num = (image1->s()==image2->s())?image2->s()-2:0; // note miss out corners.
                    //log(osg::INFO,"       below "<<num);
                    break;
                case RIGHT:
                    data1 = image1->data(image1->s()-1,1); // LEFT hand side
                    delta1 = image1->getRowSizeInBytes();
                    data2 = image2->data(0,1); // RIGHT hand side
                    delta2 = image2->getRowSizeInBytes();
                    num = (image1->t()==image2->t())?image2->t()-2:0; // note miss out corners.
                    //log(osg::INFO,"       right "<<num);
                    break;
                case ABOVE:
                    data1 = image1->data(1,image1->t()-1); // ABOVE hand side
                    delta1 = 3;
                    data2 = image2->data(1,0); // BELOW hand side
                    delta2 = 3;
                    num = (image1->s()==image2->s())?image2->s()-2:0; // note miss out corners.
                    //log(osg::INFO,"       above "<<num);
                    break;
                default :
                    //log(osg::INFO,"       default "<<num);
                    break;
                }

                for(int i=0;i<num;++i)
                {
                    unsigned char red =   (unsigned char)((((int)*data1+ (int)*data2)/2));
                    unsigned char green = (unsigned char)((((int)*(data1+1))+ (int)(*(data2+1)))/2);
                    unsigned char blue =  (unsigned char)((((int)*(data1+2))+ (int)(*(data2+2)))/2);
        #if 1
                    *data1 = red;
                    *(data1+1) = green;
                    *(data1+2) = blue;

                    *data2 = red;
                    *(data2+1) = green;
                    *(data2+2) = blue;
        #endif

        #if 0
                    *data1 = 255;
                    *(data1+1) = 0;
                    *(data1+2) = 0;

                    *data2 = 0;
                    *(data2+1) = 0;
                    *(data2+2) = 0;
        #endif
                    data1 += delta1;
                    data2 += delta2;

                    //log(osg::INFO,"    equalizing colour "<<(int)data1<<"  "<<(int)data2);

                }

            }
        }
    }
    
    osg::HeightField* heightField1 = _terrain.valid()?_terrain->_heightField.get():0;
    osg::HeightField* heightField2 = tile2->_terrain.valid()?tile2->_terrain->_heightField.get():0;

    if (heightField1 && heightField2)
    {
        //log(osg::INFO,"   Equalizing heightfield");

        float* data1 = 0;
        float* data2 = 0;
        unsigned int delta1 = 0;
        unsigned int delta2 = 0;
        int num = 0;
        
        unsigned int i1 = 0;
        unsigned int j1 = 0;
        unsigned int i2 = 0;
        unsigned int j2 = 0;
        unsigned int deltai = 0;
        unsigned int deltaj = 0;

        switch(position)
        {
        case LEFT:
            i1 = 0;
            j1 = 1;
            i2 = heightField2->getNumColumns()-1;
            j2 = 1;
            deltai = 0;
            deltaj = 1;

            data1 = &(heightField1->getHeight(0,1)); // LEFT hand side
            delta1 = heightField1->getNumColumns();
            data2 = &(heightField2->getHeight(heightField2->getNumColumns()-1,1)); // RIGHT hand side
            delta2 = heightField2->getNumColumns();
            num = (heightField1->getNumRows()==heightField2->getNumRows())?heightField1->getNumRows()-2:0; // note miss out corners.
            break;

        case BELOW:
            i1 = 1;
            j1 = 0;
            i2 = 1;
            j2 = heightField2->getNumRows()-1;
            deltai = 1;
            deltaj = 0;

            data1 = &(heightField1->getHeight(1,0)); // BELOW hand side
            delta1 = 1;
            data2 = &(heightField2->getHeight(1,heightField2->getNumRows()-1)); // ABOVE hand side
            delta2 = 1;
            num = (heightField1->getNumColumns()==heightField2->getNumColumns())?heightField1->getNumColumns()-2:0; // note miss out corners.
            break;

        case RIGHT:
            i1 = heightField1->getNumColumns()-1;
            j1 = 1;
            i2 = 0;
            j2 = 1;
            deltai = 0;
            deltaj = 1;

            data1 = &(heightField1->getHeight(heightField1->getNumColumns()-1,1)); // LEFT hand side
            delta1 = heightField1->getNumColumns();
            data2 = &(heightField2->getHeight(0,1)); // LEFT hand side
            delta2 = heightField2->getNumColumns();
            num = (heightField1->getNumRows()==heightField2->getNumRows())?heightField1->getNumRows()-2:0; // note miss out corners.
            break;

        case ABOVE:
            i1 = 1;
            j1 = heightField1->getNumRows()-1;
            i2 = 1;
            j2 = 0;
            deltai = 1;
            deltaj = 0;

            data1 = &(heightField1->getHeight(1,heightField1->getNumRows()-1)); // ABOVE hand side
            delta1 = 1;
            data2 = &(heightField2->getHeight(1,0)); // BELOW hand side
            delta2 = 1;
            num = (heightField1->getNumColumns()==heightField2->getNumColumns())?heightField1->getNumColumns()-2:0; // note miss out corners.
            break;
        default :
            break;
        }
        
        _heightDeltas[position].clear();
        _heightDeltas[position].reserve(num);
        tile2->_heightDeltas[(position+4)%NUMBER_OF_POSITIONS].clear();
        tile2->_heightDeltas[(position+4)%NUMBER_OF_POSITIONS].reserve(num);

        for(int i=0;i<num;++i)
        {
            // equalize height
            float z = (*data1 + *data2)/2.0f;

            *data1 = z;
            *data2 = z;

            data1 += delta1;
            data2 += delta2;
            
            // equailize normals
            /*
            osg::Vec2 heightDelta = (heightField1->getHeightDelta(i1,j1) +
                                    heightField2->getHeightDelta(i2,j2))*0.5f;
                                    */
            osg::Vec2 heightDelta = (getSmoothHeightDelta(heightField1, i1, j1) + getSmoothHeightDelta(heightField2, i2, j2)) * 0.5f;
                               
            // pass the normals on to the tiles.
            _heightDeltas[position].push_back(heightDelta);
            tile2->_heightDeltas[(position+4)%NUMBER_OF_POSITIONS].push_back(heightDelta);

            i1 += deltai;
            i2 += deltai;
            j1 += deltaj;
            j2 += deltaj;
            
            

        }


    }

}

void DestinationTile::equalizeBoundaries()
{
    log(osg::INFO,"DestinationTile::equalizeBoundaries()");

    equalizeCorner(LEFT_BELOW);
    equalizeCorner(BELOW_RIGHT);
    equalizeCorner(RIGHT_ABOVE);
    equalizeCorner(ABOVE_LEFT);

    equalizeEdge(LEFT);
    equalizeEdge(BELOW);
    equalizeEdge(RIGHT);
    equalizeEdge(ABOVE);
}


void DestinationTile::optimizeResolution(const bool &forceLowres)
{
    if (_terrain.valid() && _terrain->_heightField.valid())
    {
        osg::HeightField* hf = _terrain->_heightField.get();
    
        // compute min max of height field
        float minHeight = hf->getHeight(0,0);
        float maxHeight = minHeight;
        for(unsigned int r=0;r<hf->getNumRows();++r)
        {
            for(unsigned int c=0;c<hf->getNumColumns();++c)
            {
                float h = hf->getHeight(c,r);
                if (h<minHeight) minHeight = h;
                if (h>maxHeight) maxHeight = h;
            }
        }

        if (minHeight==maxHeight)
        {
            log(osg::INFO,"******* We have a flat tile ******* ");

            unsigned int minimumSize = 8;

            unsigned int numColumns = minimumSize;
            unsigned int numRows = minimumSize;
            
            if (!forceLowres) {
                // Rather use previously saved size than default 8x8, to avoid t-vertices
                if (_terrain->_dataSet->_flatNumCols != 0)
                    numColumns = _terrain->_dataSet->_flatNumCols;
                if (_terrain->_dataSet->_flatNumRows != 0)
                    numRows = _terrain->_dataSet->_flatNumRows;
            }

            float ratio_y_over_x = (_extents.yMax()-_extents.yMin())/(_extents.xMax()-_extents.xMin());
            if (ratio_y_over_x > 1.2) numRows = (unsigned int)ceilf((float)numRows*ratio_y_over_x);
            else if (ratio_y_over_x < 0.8) numColumns = (unsigned int)ceilf((float)numColumns/ratio_y_over_x);
            
            _flat = true;

            hf->allocate(numColumns,numRows);
            hf->setOrigin(osg::Vec3(_extents.xMin(),_extents.yMin(),0.0f));
            hf->setXInterval((_extents.xMax()-_extents.xMin())/(float)(numColumns-1));
            hf->setYInterval((_extents.yMax()-_extents.yMin())/(float)(numRows-1));

            for(unsigned int r=0;r<numRows;++r)
            {
                for(unsigned int c=0;c<numColumns;++c)
                {
                    hf->setHeight(c,r,minHeight);
                }
            }
        }
    }
}

void DestinationTile::addNodeToScene(osg::Node* node, bool transformIfRequired)
{
    if (!_createdScene) _createdScene = new osg::Group;
    
    osg::MatrixTransform* transform = dynamic_cast<osg::MatrixTransform*>(_createdScene.get());
    if (transformIfRequired && transform)
    {
        transform->addChild(node);
    }
    else
    {
        osg::Group* group = dynamic_cast<osg::Group*>(_createdScene.get());
        if (!group)
        {
            group = new osg::Group;
            group->addChild(_createdScene.get());
            _createdScene = group;
        }
    
        group->addChild(node);
    }
}


namespace
{
    // Returns true when a shapefile node has been tagged as a Delaunay constraint, in which
    // case its geometry must not be added to the resulting scene.
    bool isConstraintShapeFile(osg::Node *node)
    {
        if (!node) return false;

        const osg::Node::DescriptionList &descriptions = node->getDescriptions();
        for (osg::Node::DescriptionList::const_iterator ditr = descriptions.begin(); ditr != descriptions.end(); ++ditr)
        {
            if (*ditr == "CONSTRAINT") return true;
        }
        return false;
    }
}


osg::Node* DestinationTile::createScene()
{
    if (_createdScene.valid()) return _createdScene.get();

    if (_dataSet->getGeometryType()==DataSet::HEIGHT_FIELD)
    {
        _createdScene = createHeightField();
    }
    else if (_dataSet->getGeometryType()==DataSet::TERRAIN)
    {
        _createdScene = createTerrainTile();
    }
    else
    {
        _createdScene = createPolygonal();
    }
    
    if (_models.valid())
    {
        if (_dataSet->getModelPlacer())
        {
            for(ModelList::iterator itr = _models->_models.begin();
                itr != _models->_models.end();
                ++itr)
            {
                _dataSet->getModelPlacer()->place(*this, itr->get());
            }
        }
        else
        {
            for(ModelList::iterator itr = _models->_models.begin();
                itr != _models->_models.end();
                ++itr)
            {
                addNodeToScene(itr->get());
            }
        }
        
        if (_dataSet->getShapeFilePlacer())
        {
            for(ModelList::iterator itr = _models->_shapeFiles.begin();
                itr != _models->_shapeFiles.end();
                ++itr)
            {
                // Shapefiles tagged CONSTRAINT have only been used as Delaunay constraints,
                // so their geometry must not be added to the resulting scene.
                if (isConstraintShapeFile(itr->get())) continue;

                _dataSet->getShapeFilePlacer()->place(*this, itr->get());
            }
        }
        else
        {
            for(ModelList::iterator itr = _models->_shapeFiles.begin();
                itr != _models->_shapeFiles.end();
                ++itr)
            {
                // Skip CONSTRAINT shapefiles here too, otherwise their geometry would be
                // baked straight into the scene even though it is only a triangulation constraint.
                if (isConstraintShapeFile(itr->get())) continue;

                addNodeToScene(itr->get());
            }
        }
    }
    
    return _createdScene.get();
}

struct QuantizeOperator
{
    QuantizeOperator(unsigned int rowSize, int bits, bool errorDiffusion):
        _rowSize(rowSize),
        _bits(bits),
        _errorDiffusion(errorDiffusion),
        _i(0)
    {
        _max = float((2 << (_bits-1))-1);
        _currentRow.resize(rowSize);
        _nextRow.resize(rowSize);
    }

    typedef std::vector<osg::Vec4> Errors;

    void quantize(float& v, int colour_index) const
    {
        if (_max<255.0)
        {
            //osg::notify(osg::NOTICE)<<"quantizing "<<max<<std::endl;

            if (_errorDiffusion)
            {
                float new_v = v - _currentRow[_i][colour_index];
                new_v = floorf(new_v*_max+0.499999f) / _max;
                if (new_v<0.0f) new_v=0.0f;
                if (new_v>1.0f) new_v=1.0f;

                float new_error = (new_v-v);
                v = new_v;

                if (_i+1<_rowSize)
                {
                    _currentRow[_i+1][colour_index] += new_error*0.33;
                    _nextRow[_i+1][colour_index] += new_error*0.16;
                }
                if (_i>0)
                {
                    _nextRow[_i-1][colour_index] += new_error*0.16;
                }
                _nextRow[_i][colour_index] += new_error*0.33;

            }
            else
            {
                v = floorf(v*_max+0.499999f) / _max;
            }
        }
    }

    inline void luminance(float& l) const { quantize(l,0); }
    inline void alpha(float& a) const { quantize(a,3); }
    inline void luminance_alpha(float& l,float& a) const { quantize(l,0); quantize(a,3); }
    inline void rgb(float& r,float& g,float& b) const { quantize(r,0); quantize(g,1); quantize(b,2); }
    inline void rgba(float& r,float& g,float& b,float& a) const { quantize(r,0); quantize(g,1); quantize(b,2); quantize(a,3); }

    unsigned int                _rowSize;
    int                         _bits;
    bool                        _errorDiffusion;
    float                       _max;
    mutable unsigned int        _i;
    mutable Errors              _currentRow;
    mutable Errors              _nextRow;
};

osg::StateSet* DestinationTile::createStateSet()
{
    if (_stateset.valid()) return _stateset.get();

    if (_imageLayerSet.empty()) return 0;

    unsigned int numValidImagerLayers = 0;
    unsigned int layerNum;
    for(layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
        if (getImageSet(layerNum).valid())
        {
            ++numValidImagerLayers;
        }
    }
    
    if (numValidImagerLayers==0) return 0;

    _stateset = new osg::StateSet;

    for(layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
        ImageSet& imageSet = getImageSet(layerNum);
        if (imageSet._layerSetImageDataMap.empty()) continue;
                
        ImageData& imageData = imageSet._layerSetImageDataMap.begin()->second;
        if (!imageData._imageDestination.valid() || !imageData._imageDestination->_image.valid()) continue;
        
        osg::Image* image = imageData._imageDestination->_image.get();
        std::string imageExtension = osgDB::getFileExtension(image->getFileName());

        osg::Texture2D* texture = new osg::Texture2D;
        
        texture->setImage(image);
        texture->setWrap(osg::Texture::WRAP_S,osg::Texture::CLAMP_TO_EDGE);
        texture->setWrap(osg::Texture::WRAP_T,osg::Texture::CLAMP_TO_EDGE);
        switch (getImageOptions(layerNum)->getMipMappingMode())
        {
          case(DataSet::NO_MIP_MAPPING):
            {
                log(osg::NOTICE,"DestinationTile::createStateSet() - DataSet::NO_MIP_MAPPING");
            
                texture->setFilter(osg::Texture::MIN_FILTER,osg::Texture::LINEAR);
                texture->setFilter(osg::Texture::MAG_FILTER,osg::Texture::LINEAR);
            }
            break;
          case(DataSet::MIP_MAPPING_HARDWARE):
            {
                log(osg::NOTICE,"DestinationTile::createStateSet() - DataSet::MIP_MAPPING_HARDWARE");
                texture->setFilter(osg::Texture::MIN_FILTER,osg::Texture::LINEAR_MIPMAP_LINEAR);
                texture->setFilter(osg::Texture::MAG_FILTER,osg::Texture::LINEAR);
            }
            break;
          case(DataSet::MIP_MAPPING_IMAGERY):
            {
                log(osg::NOTICE,"DestinationTile::createStateSet() - DataSet::MIP_MAPPING_IMAGERY");
                texture->setFilter(osg::Texture::MIN_FILTER,osg::Texture::LINEAR_MIPMAP_LINEAR);
                texture->setFilter(osg::Texture::MAG_FILTER,osg::Texture::LINEAR);
            }
            break;
        }

        texture->setMaxAnisotropy(getImageOptions(layerNum)->getMaxAnisotropy());
        _stateset->setTextureAttributeAndModes(layerNum,texture,osg::StateAttribute::ON);

        bool inlineImageFile = _dataSet->getDestinationTileExtension()==".ive" || _dataSet->getDestinationTileExtension()==".osgb" ;
        bool compressedImageSupported = inlineImageFile || imageExtension=="dds";
        bool mipmapImageSupported = compressedImageSupported; // inlineImageFile;
        
        
        if (getImageOptions(layerNum)->getImageryQuantization()!=0 &&
            getImageOptions(layerNum)->getImageryQuantization()<8)
        {
            
            log(osg::NOTICE,"Quantize image to %i bits",getImageOptions(layerNum)->getImageryQuantization());
            osg::modifyImage(image, QuantizeOperator(image->s(), getImageOptions(layerNum)->getImageryQuantization(), getImageOptions(layerNum)->getImageryErrorDiffusion()));
        }
        
        // int minumCompressedTextureSize = 64;
        // int minumDXT3CompressedTextureSize = 256;
        
        osg::Texture::InternalFormatMode internalFormatMode = osg::Texture::USE_IMAGE_DATA_FORMAT;
        switch(getImageOptions(layerNum)->getTextureType())
        {
            case(BuildOptions::RGB_S3TC_DXT1): internalFormatMode = osg::Texture::USE_S3TC_DXT1_COMPRESSION; break;
            case(BuildOptions::RGBA_S3TC_DXT1): internalFormatMode = osg::Texture::USE_S3TC_DXT1_COMPRESSION; break;
            case(BuildOptions::RGBA_S3TC_DXT3): internalFormatMode = osg::Texture::USE_S3TC_DXT3_COMPRESSION; break;
            case(BuildOptions::RGBA_S3TC_DXT5): internalFormatMode = osg::Texture::USE_S3TC_DXT5_COMPRESSION; break;
            case(BuildOptions::ARB_COMPRESSED): internalFormatMode = osg::Texture::USE_ARB_COMPRESSION; break;
            case(BuildOptions::COMPRESSED_TEXTURE): internalFormatMode = osg::Texture::USE_S3TC_DXT1_COMPRESSION; break;            
            case(BuildOptions::COMPRESSED_RGBA_TEXTURE): internalFormatMode = osg::Texture::USE_S3TC_DXT3_COMPRESSION; break;
            default: break;
        }
        
        bool compressedImageRequired = (internalFormatMode != osg::Texture::USE_IMAGE_DATA_FORMAT);
        //  image->s()>=minumCompressedTextureSize && image->t()>=minumCompressedTextureSize &&

        if (compressedImageSupported && compressedImageRequired &&
           (image->getPixelFormat()==GL_RGB || image->getPixelFormat()==GL_RGBA))
        {
            log(osg::NOTICE,"Compressed image");
        
            bool generateMiMap = getImageOptions(layerNum)->getMipMappingMode()==DataSet::MIP_MAPPING_IMAGERY;
            bool resizePowerOfTwo = getImageOptions(layerNum)->getPowerOfTwoImages();
            vpb::compress(*_dataSet->getState(),*texture,internalFormatMode,generateMiMap,resizePowerOfTwo,_dataSet->getCompressionMethod(),_dataSet->getCompressionQuality());

            log(osg::INFO,">>>>>>>>>>>>>>>compressed image.<<<<<<<<<<<<<<");

        }
        else
        {
            log(osg::NOTICE,"Non compressed image mipmapImageSupported=%i imageExtension=%s",mipmapImageSupported,imageExtension.c_str());

            if (_dataSet->getTextureType()==DataSet::RGB_16 && image->getPixelFormat()==GL_RGB)
            {
                image->scaleImage(image->s(),image->t(),image->r(),GL_UNSIGNED_SHORT_5_6_5);
            }
            else if (_dataSet->getTextureType()==DataSet::RGBA_16 && image->getPixelFormat()==GL_RGBA)
            {
                image->scaleImage(image->s(),image->t(),image->r(),GL_UNSIGNED_SHORT_5_5_5_1);
            }

            if (mipmapImageSupported && getImageOptions(layerNum)->getMipMappingMode()==DataSet::MIP_MAPPING_IMAGERY)
            {
                log(osg::NOTICE,"Doing mipmapping");

                bool resizePowerOfTwo = getImageOptions(layerNum)->getPowerOfTwoImages();
                vpb::generateMipMap(*_dataSet->getState(),*texture,resizePowerOfTwo,_dataSet->getCompressionMethod());

                log(osg::INFO,">>>>>>>>>>>>>>>mip mapped image.<<<<<<<<<<<<<<");

            }
        }
    }
    
    switch(_dataSet->getLayerInheritance())
    {
        case(BuildOptions::INHERIT_LOWEST_AVAILABLE):
        {
            osg::StateAttribute* texture = 0;
            // first look for an available texture
            for(layerNum=0;
                layerNum<_dataSet->getNumOfTextureLevels() && texture==0;
                ++layerNum)
            {
                texture = _stateset->getTextureAttribute(layerNum,osg::StateAttribute::TEXTURE);
            }

            if (texture)
            {
                // now fill in any blanks
                for(layerNum=0;
                    layerNum<_dataSet->getNumOfTextureLevels();
                    ++layerNum)
                {
                    if (!_stateset->getTextureAttribute(layerNum,osg::StateAttribute::TEXTURE))
                    {
                        _stateset->setTextureAttributeAndModes(layerNum,texture,osg::StateAttribute::ON);
                    }
                }
            }
            break;
        }
        case(BuildOptions::INHERIT_NEAREST_AVAILABLE):
        {
            osg::StateAttribute* texture = 0;
            unsigned int noBlanks = 0;
            for(unsigned int layerNum=0;
                layerNum<_dataSet->getNumOfTextureLevels();
                ++layerNum)
            {
                osg::StateAttribute* localTexture = _stateset->getTextureAttribute(layerNum,osg::StateAttribute::TEXTURE);
                if (localTexture) texture = localTexture;
                else if (texture) _stateset->setTextureAttributeAndModes(layerNum,texture,osg::StateAttribute::ON);
                else ++noBlanks;
            }
        
            if (noBlanks>0 && noBlanks != _dataSet->getNumOfTextureLevels())
            {
                // inherit downards to fill in any blanks
                for(int layerNum=_dataSet->getNumOfTextureLevels()-1;
                    layerNum>=0;
                    --layerNum)
                {
                    osg::StateAttribute* localTexture = _stateset->getTextureAttribute(layerNum,osg::StateAttribute::TEXTURE);
                    if (localTexture) texture = localTexture;
                    else if (texture) _stateset->setTextureAttributeAndModes(layerNum,texture,osg::StateAttribute::ON);
                }
            }
            break;
        }
        case(BuildOptions::NO_INHERITANCE):
        {
            // do nothing..
            break;
        }
    }

    if(_dataSet->getCompressionMethod() == vpb::BuildOptions::GL_DRIVER) {
        _dataSet->getState()->checkGLErrors("DestinationTile::createStateSet()");
    }

    return _stateset.get();
}

osg::StateSet* DestinationTile::createDefaultGeometryAndStateSet(osg::Geometry *geometry)
{
    _stateset = new osg::StateSet();
    _stateset->setTextureAttributeAndModes(0, _defaultTexture, osg::StateAttribute::ON);
    osg::Array *array = geometry->getVertexArray();
    if (array) {
        double defaultWidth = _defaultTexture->getImage()->s() * _defaultTextureResolution;
        double defaultHeight = _defaultTexture->getImage()->t() * _defaultTextureResolution;
        osg::Vec2 offset(fmod(_extents.xMin(), defaultWidth), fmod(_extents.yMin(), defaultHeight));
        osg::Vec2 size(_extents.xMax() - _extents.xMin(), _extents.yMax() - _extents.yMin());
        osg::Vec2 localLowerLeft = osg::Vec2(_extents.xMin() - _localToWorld(3, 0), _extents.yMin() -  _localToWorld(3, 1));
        osg::Vec3Array *vertices = dynamic_cast<osg::Vec3Array *>(array);
        osg::Vec2Array *textureCoords = new osg::Vec2Array();
        for (osg::Vec3Array::iterator iter = vertices->begin(); iter != vertices->end(); ++iter) {
            textureCoords->push_back(osg::Vec2(
                (iter->x() - localLowerLeft.x() + offset.x()) / defaultWidth,
                (iter->y() - localLowerLeft.y() + offset.y()) / defaultHeight
            ));
        }
        geometry->setTexCoordArray(0, textureCoords);
    }
    return _stateset;
}

osg::Node* DestinationTile::createHeightField()
{
    osg::ShapeDrawable* shapeDrawable = 0;
    
    if (!_terrain) _terrain = new DestinationData(_dataSet);
    
    if (!_terrain->_heightField)
    {
        log(osg::INFO,"**** No terrain to build tile from use flat terrain fallback ****");
        // create a dummy height field to file in the gap
        _terrain->_heightField = new osg::HeightField;

        unsigned int numColumns = 8;
        unsigned int numRows = 8;

        // Rather use previously saved size than default 8x8, to avoid t-vertices
        if (_terrain->_dataSet->_flatNumCols != 0)
          numColumns = _terrain->_dataSet->_flatNumCols;
        if (_terrain->_dataSet->_flatNumRows != 0)
          numRows = _terrain->_dataSet->_flatNumRows;

        _terrain->_heightField->allocate(numColumns, numRows);
        _terrain->_heightField->setOrigin(osg::Vec3(_extents.xMin(),_extents.yMin(),0.0f));
        _terrain->_heightField->setXInterval(_extents.xMax()-_extents.xMin()/7.0);
        _terrain->_heightField->setYInterval(_extents.yMax()-_extents.yMin()/7.0);
    }

    osg::HeightField* hf = _terrain->_heightField.get();
    shapeDrawable = new osg::ShapeDrawable(hf);
    if (!shapeDrawable) return 0;

    hf->setSkirtHeight(shapeDrawable->getBound().radius()*_dataSet->getSkirtRatio());

    osg::StateSet* stateset = createStateSet();
    if (stateset)
    {
        shapeDrawable->setStateSet(stateset);
    }
    
    osg::Geode* geode = new osg::Geode;
    geode->addDrawable(shapeDrawable);
    
    return geode;

}

osg::ClusterCullingCallback* DestinationTile::createClusterCullingCallback()
{
    // make sure we are dealing with a geocentric database
    if (!_dataSet->mapLatLongsToXYZ()) return 0;

    osg::HeightField* grid = _terrain.valid() ? _terrain->_heightField.get() : 0;
    if (!grid) return 0;

    const osg::EllipsoidModel* et = _dataSet->getEllipsoidModel();
    double globe_radius = et ? et->getRadiusPolar() : 1.0;
    unsigned int numColumns = grid->getNumColumns();
    unsigned int numRows = grid->getNumRows();


    double midLong = grid->getOrigin().x()+grid->getXInterval()*((double)(numColumns-1))*0.5;
    double midLat = grid->getOrigin().y()+grid->getYInterval()*((double)(numRows-1))*0.5;
    double midZ = grid->getOrigin().z();

    double midX,midY;
    et->convertLatLongHeightToXYZ(osg::DegreesToRadians(midLat),osg::DegreesToRadians(midLong),midZ, midX,midY,midZ);

    osg::Vec3 center_position(midX,midY,midZ);

    osg::Vec3 center_normal(midX,midY,midZ);
    center_normal.normalize();
    
    osg::Vec3 transformed_center_normal = center_normal;

    unsigned int r,c;
    
    // populate the vertex/normal/texcoord arrays from the grid.
    double orig_X = grid->getOrigin().x();
    double delta_X = grid->getXInterval();
    double orig_Y = grid->getOrigin().y();
    double delta_Y = grid->getYInterval();
    double orig_Z = grid->getOrigin().z();


    float min_dot_product = 1.0f;
    float max_cluster_culling_height = 0.0f;
    float max_cluster_culling_radius = 0.0f;

    for(r=0;r<numRows;++r)
    {
        for(c=0;c<numColumns;++c)
        {
            double X = orig_X + delta_X*(double)c;
            double Y = orig_Y + delta_Y*(double)r;
            double Z = orig_Z + grid->getHeight(c,r);
            if (std::isnan(Z))
                Z = 0.0;

            double height = Z;

            et->convertLatLongHeightToXYZ(osg::DegreesToRadians(Y),osg::DegreesToRadians(X),Z,
                                         X,Y,Z);

            osg::Vec3d v(X,Y,Z);
            osg::Vec3 dv = v - center_position;
            double d = sqrt(dv.x()*dv.x() + dv.y()*dv.y() + dv.z()*dv.z());
            double theta = acos( globe_radius/ (globe_radius + fabs(height)) );
            double phi = 2.0 * asin (d*0.5/globe_radius); // d/globe_radius;
            double beta = theta+phi;
            double cutoff = osg::PI_2 - 0.1;
            
            //log(osg::INFO,"theta="<<theta<<"\tphi="<<phi<<" beta "<<beta);
            if (phi<cutoff && beta<cutoff)
            {

                float local_dot_product = -sin(theta + phi);
                float local_m = globe_radius*( 1.0/ cos(theta+phi) - 1.0);
                float local_radius = static_cast<float>(globe_radius * tan(beta)); // beta*globe_radius;
                min_dot_product = osg::minimum(min_dot_product, local_dot_product);
                max_cluster_culling_height = osg::maximum(max_cluster_culling_height,local_m);
                max_cluster_culling_radius = osg::maximum(max_cluster_culling_radius,local_radius);
            }
            else
            {
                //log(osg::INFO,"Turning off cluster culling for wrap around tile.");
                return 0;
            }
        }
    }
    

    // set up cluster cullling
    osg::ClusterCullingCallback* ccc = new osg::ClusterCullingCallback;

    ccc->set(center_position + transformed_center_normal*max_cluster_culling_height ,
             transformed_center_normal,
             min_dot_product,
             max_cluster_culling_radius);

    return ccc;
}

osg::Node* DestinationTile::createTerrainTile()
{
    if (!_terrain) _terrain = new DestinationData(_dataSet);

    // call createStateSet() here even when we don't use it directly as
    // we still want any OpenGL compression and mipmap generation that it'll provide, will
    // replace with a more tuned implementation later.
    createStateSet();

    // create a default height field when non has already been created.
    if (!_terrain->_heightField)
    {
        log(osg::INFO,"**** No terrain to build tile from use flat terrain fallback ****");
        // create a dummy height field to file in the gap
        _terrain->_heightField = new osg::HeightField;

        unsigned int numColumns = 8;
        unsigned int numRows = 8;

        // Rather use previously saved size than default 8x8, to avoid t-vertices
        if (_terrain->_dataSet->_flatNumCols != 0)
          numColumns = _terrain->_dataSet->_flatNumCols;
        if (_terrain->_dataSet->_flatNumRows != 0)
          numRows = _terrain->_dataSet->_flatNumRows;

        _terrain->_heightField->allocate(numColumns, numRows);
        _terrain->_heightField->setOrigin(osg::Vec3(_extents.xMin(),_extents.yMin(),0.0f));
        _terrain->_heightField->setXInterval((_extents.xMax()-_extents.xMin())/7.0);
        _terrain->_heightField->setYInterval((_extents.yMax()-_extents.yMin())/7.0);
    }


    osg::HeightField* hf = _terrain->_heightField.get();
    osg::EllipsoidModel* em = _dataSet->getEllipsoidModel();
       
    // set up the locator place the data all in the correction position
    osgTerrain::Locator* locator = new osgTerrain::Locator;
    locator->setEllipsoidModel(em);
    
    if (_dataSet->getDestinationCoordinateSystemNode())
    {
        locator->setFormat(_dataSet->getDestinationCoordinateSystemNode()->getFormat());
        locator->setCoordinateSystem(_dataSet->getDestinationCoordinateSystemNode()->getCoordinateSystem());
    }
    
    
    double radius = (_extents._max-_extents._min).length()*0.5;
    
    if (_dataSet->getConvertFromGeographicToGeocentric())
    {
        locator->setCoordinateSystemType(osgTerrain::Locator::GEOCENTRIC);
        locator->setTransformAsExtents(osg::DegreesToRadians(_extents.xMin()),
                                       osg::DegreesToRadians(_extents.yMin()),
                                       osg::DegreesToRadians(_extents.xMax()),
                                       osg::DegreesToRadians(_extents.yMax()));

        if (em)
        {
            double midLong = hf->getOrigin().x() + hf->getXInterval()*((double)(hf->getNumColumns()-1))*0.5;
            double midLat = hf->getOrigin().y() + hf->getYInterval()*((double)(hf->getNumRows()-1))*0.5;

            double X,Y,Z = hf->getOrigin().z();
            em->convertLatLongHeightToXYZ(osg::DegreesToRadians(midLat),osg::DegreesToRadians(midLong),Z, X,Y,Z);
            osg::Vec3d center_position(X,Y,Z);

            Z = hf->getOrigin().z();
            em->convertLatLongHeightToXYZ(osg::DegreesToRadians(hf->getOrigin().y()),osg::DegreesToRadians(hf->getOrigin().x()),Z, X,Y,Z);
            osg::Vec3d origin(X,Y,Z);
            
            radius = (origin-center_position).length();
        }

    }
    else
    {
        locator->setTransformAsExtents(_extents.xMin(),
                                       _extents.yMin(),
                                       _extents.xMax(),
                                       _extents.yMax());

        locator->setCoordinateSystemType(osgTerrain::Locator::PROJECTED);
        // locator->setCoordinateSystemType(osgTerrain::Locator::GEOGRAPHIC);
    }

    // need to work out what the skirt should be...
    hf->setSkirtHeight(radius*_dataSet->getSkirtRatio());

    // create the terrain node that we'll hang the height field off
    osgTerrain::TerrainTile* terrainTile = new osgTerrain::TerrainTile;

    // set the location of the tile
    terrainTile->setLocator(locator);

    // set the tile ID
    terrainTile->setTileID(osgTerrain::TileID(_level, _tileX, _tileY));

    // set the blending policy (defaults to INEHRIT).
    terrainTile->setBlendingPolicy(static_cast<osgTerrain::TerrainTile::BlendingPolicy>(_dataSet->getBlendingPolicy()));

    // assign height field
    {
        osgTerrain::HeightFieldLayer* hfLayer = new osgTerrain::HeightFieldLayer;
        hfLayer->setHeightField(hf);
        hfLayer->setLocator(locator);
        
        terrainTile->setElevationLayer(hfLayer);
    }
    

    // assign the imagery
    for(unsigned int layerNum=0;
        layerNum<getNumLayers();
        ++layerNum)
    {
        osg::Texture::FilterMode minFilter = getImageOptions(layerNum)->getMipMappingMode()==BuildOptions::NO_MIP_MAPPING ?
                        osg::Texture::LINEAR :
                        osg::Texture::LINEAR_MIPMAP_LINEAR;

        osg::Texture::FilterMode magFilter = osg::Texture::LINEAR;

        ImageSet& imageSet = getImageSet(layerNum);
        if (imageSet._layerSetImageDataMap.empty()) continue;
        
        if (imageSet._layerSetImageDataMap.size()>1 || 
            !(imageSet._layerSetImageDataMap.begin()->first.empty()))
        {
            log(osg::NOTICE,"Have optional layers = %i",imageSet._layerSetImageDataMap.size());
            osgTerrain::SwitchLayer* switchLayer = new osgTerrain::SwitchLayer;
            switchLayer->setLocator(locator);
            switchLayer->setMinFilter(minFilter);
            switchLayer->setMagFilter(magFilter);
            for(ImageSet::LayerSetImageDataMap::iterator litr = imageSet._layerSetImageDataMap.begin();
                litr != imageSet._layerSetImageDataMap.end();
                ++litr)
            {
                ImageData& imageData = litr->second;
                if (imageData._imageDestination.valid() && imageData._imageDestination->_image.valid())
                {
                    osg::Image* image = imageData._imageDestination->_image.get();

                    osgTerrain::ImageLayer* imageLayer = new osgTerrain::ImageLayer;
                    imageLayer->setMinFilter(minFilter);
                    imageLayer->setMagFilter(magFilter);
                    imageLayer->setImage(image);
                    imageLayer->setSetName(litr->first);
                    imageLayer->setLocator(locator);

                    switchLayer->addLayer(imageLayer);

                }
            }
            terrainTile->setColorLayer(layerNum, switchLayer);
        }
        else
        {
            ImageData& imageData = imageSet._layerSetImageDataMap.begin()->second;
            if (imageData._imageDestination.valid() && imageData._imageDestination->_image.valid())
            {
                osg::Image* image = imageData._imageDestination->_image.get();

                osgTerrain::ImageLayer* imageLayer = new osgTerrain::ImageLayer;
                imageLayer->setImage(image);
                imageLayer->setLocator(locator);
                imageLayer->setMinFilter(minFilter);
                imageLayer->setMagFilter(magFilter);

                terrainTile->setColorLayer(layerNum, imageLayer);
            }
        }
    }

    switch(_dataSet->getLayerInheritance())
    {
        case(BuildOptions::INHERIT_LOWEST_AVAILABLE):
        {
            osgTerrain::Layer* layer = 0;
            // first look for an available Layer
            for(unsigned int layerNum=0;
                layerNum<_dataSet->getNumOfTextureLevels() && layer==0;
                ++layerNum)
            {
                layer = terrainTile->getColorLayer(layerNum);
            }

            if (layer)
            {
                // now fill in any blanks
                for(unsigned int layerNum=0;
                    layerNum<_dataSet->getNumOfTextureLevels();
                    ++layerNum)
                {
                    if (!terrainTile->getColorLayer(layerNum))
                    {
                        terrainTile->setColorLayer(layerNum,layer);
                    }
                }
            }
            break;
        }
        case(BuildOptions::INHERIT_NEAREST_AVAILABLE):
        {
            osgTerrain::Layer* layer = 0;
            unsigned int noBlanks = 0;
            for(unsigned int layerNum=0;
                layerNum<_dataSet->getNumOfTextureLevels();
                ++layerNum)
            {
                osgTerrain::Layer* localLayer = terrainTile->getColorLayer(layerNum);
                if (localLayer) layer = localLayer;
                else if (layer) terrainTile->setColorLayer(layerNum, layer);
                else ++noBlanks;
            }
        
            if (noBlanks>0 && noBlanks != _dataSet->getNumOfTextureLevels())
            {
                // inherit downards to fill in any blanks
                for(int layerNum=_dataSet->getNumOfTextureLevels()-1;
                    layerNum>=0;
                    --layerNum)
                {
                    osgTerrain::Layer* localLayer = terrainTile->getColorLayer(layerNum);
                    if (localLayer) layer = localLayer;
                    else if (layer) terrainTile->setColorLayer(layerNum, layer);
                }
            }
            break;
        }
        case(BuildOptions::NO_INHERITANCE):
        {
            // do nothing..
            break;
        }
    }

    
    // assign cluster culling callback to terrain
    terrainTile->setCullCallback(createClusterCullingCallback());
    
    return terrainTile;
}


static inline osg::Vec3 computeLocalSkirtVector(const osg::EllipsoidModel* et, const osg::HeightField* grid, unsigned int i, unsigned int j, float length, bool useLocalToTileTransform, const osg::Matrixd& localToWorld)
{
    // no local to tile transform + mapping from lat+longs to XYZ so we need to use
    // a rotatated skirt vector - use the gravity vector.
    double longitude = grid->getOrigin().x()+grid->getXInterval()*((double)(i));
    double latitude = grid->getOrigin().y()+grid->getYInterval()*((double)(j));
    double midZ = grid->getOrigin().z();
    double X,Y,Z;
    et->convertLatLongHeightToXYZ(osg::DegreesToRadians(latitude),osg::DegreesToRadians(longitude),midZ,X,Y,Z);
    osg::Vec3 gravitationVector = et->computeLocalUpVector(X,Y,Z);
    gravitationVector.normalize();

    if (useLocalToTileTransform) gravitationVector = osg::Matrixd::transform3x3(localToWorld,gravitationVector);

    return gravitationVector * -length;
}

// Inverse of the transform applied when the constraint vertices were built, so a triangulation
// vertex can be reported in the coordinate system the source data was given in.
static osg::Vec3d computeGlobalConstraintPosition(
    const std::vector<CDT::V2d<float> > &vertices,
    const std::vector<float> &heights,
    CDT::VertInd index,
    const osg::EllipsoidModel* et,
    bool mapLatLongsToXYZ,
    bool useLocalToTileTransform,
    const osg::Matrixd& localToWorld)
{
    if (index >= vertices.size()) return osg::Vec3d(0.0, 0.0, 0.0);

    const CDT::V2d<float> &v = vertices[index];
    osg::Vec3d pos(v.x, v.y, index < heights.size() ? heights[index] : 0.0f);

    if (useLocalToTileTransform) pos = pos * localToWorld;

    if (mapLatLongsToXYZ && et)
    {
        double latitude, longitude, height;
        et->convertXYZToLatLongHeight(pos.x(), pos.y(), pos.z(), latitude, longitude, height);
        pos.set(osg::RadiansToDegrees(longitude), osg::RadiansToDegrees(latitude), height);
    }

    return pos;
}

namespace
{
    inline int ringWindingNumber(float x, float y, const std::vector<osg::Vec2> &ring);
    inline bool windingInsideRings(float x, float y, const std::vector<std::vector<osg::Vec2> > &rings);

    // Nonzero-winding point-in-polygon test across every ring.
    // This keeps nested/overlapping same-orientation constraints inside instead of cancelling
    // them out (which parity-based odd/even would do), while opposite-wound holes still cancel.
    inline bool insideConstraintRings(float x, float y, const std::vector<std::vector<osg::Vec2> > &rings)
    {
        return windingInsideRings(x, y, rings);
    }

    // Signed winding contribution of a single ring around (x, y), traversed in vertex order.
    // The sign follows the ring's orientation, so outer rings and their (oppositely wound) holes
    // cancel, while two same-orientation rings that overlap accumulate instead of cancelling.
    inline int ringWindingNumber(float x, float y, const std::vector<osg::Vec2> &ring)
    {
        int wn = 0;
        size_t n = ring.size();
        for (size_t k = 0; k < n; ++k) {
            const osg::Vec2 &a = ring[k];
            const osg::Vec2 &b = ring[(k + 1) % n];
            // isLeft > 0 when (x, y) is left of the directed edge a->b.
            float isLeft = (b.x() - a.x()) * (y - a.y()) - (x - a.x()) * (b.y() - a.y());
            if (a.y() <= y) {
                if (b.y() > y && isLeft > 0.0f) ++wn;     // upward crossing to the left
            }
            else {
                if (b.y() <= y && isLeft < 0.0f) --wn;    // downward crossing to the right
            }
        }
        return wn;
    }

    // Nonzero-winding inclusion across all of a group's rings. Unlike the even-odd rule this keeps
    // a point that is covered by two overlapping/crossing constraint areas classified as inside
    // (the windings add up) instead of cancelling it back out to the terrain, while holes wound
    // opposite to their outer ring still subtract correctly.
    inline bool windingInsideRings(float x, float y, const std::vector<std::vector<osg::Vec2> > &rings)
    {
        int wn = 0;
        for (size_t r = 0; r < rings.size(); ++r)
            wn += ringWindingNumber(x, y, rings[r]);
        return wn != 0;
    }

    inline osg::Vec4 ringsBounds(const std::vector<std::vector<osg::Vec2> > &rings)
    {
        float minX = FLT_MAX, minY = FLT_MAX, maxX = -FLT_MAX, maxY = -FLT_MAX;
        for (size_t r = 0; r < rings.size(); ++r) {
            const std::vector<osg::Vec2> &ring = rings[r];
            for (size_t i = 0; i < ring.size(); ++i) {
                const osg::Vec2 &v = ring[i];
                if (v.x() < minX) minX = v.x();
                if (v.x() > maxX) maxX = v.x();
                if (v.y() < minY) minY = v.y();
                if (v.y() > maxY) maxY = v.y();
            }
        }
        return osg::Vec4(minX, minY, maxX, maxY);
    }

    // Returns the index of the last constraint group (shape file) whose area contains (x, y),
    // or -1 when the point lies outside every group. Groups are stored in the order the shape
    // files appear in the constraints file, so returning the last match means a later constraint
    // wins where two constraint areas overlap or cross. The nonzero-winding test keeps points in
    // an overlap attributed to a constraint (rather than falling through to the terrain) while
    // still respecting each file's holes.
    inline int constraintGroupForPoint(
        float x, float y,
        const std::vector<std::vector<std::vector<osg::Vec2> > > &groupRings,
        const std::vector<osg::Vec4> &groupBounds)
    {
        int result = -1;
        for (size_t g = 0; g < groupRings.size(); ++g) {
            const osg::Vec4 &b = groupBounds[g];
            if (x < b[0] || x > b[2] || y < b[1] || y > b[3])
                continue;

            if (windingInsideRings(x, y, groupRings[g]))
                result = (int)g;
        }
        return result;
    }

    // Drops border vertices (and their index-aligned heights) that fall inside a constraint
    // area, but always keeps the first and last vertex so the tile outline stays connected at
    // its corners. Uses the same nonzero-winding rule as the worst-point search.
    inline void removeBorderVerticesInConstraints(
        std::vector<CDT::V2d<float> > &vertices,
        std::vector<float> &heights,
        const std::vector<std::vector<osg::Vec2> > &rings)
    {
        if (vertices.size() <= 2 || rings.empty()) return;

        std::vector<CDT::V2d<float> > keptVertices;
        std::vector<float> keptHeights;
        keptVertices.reserve(vertices.size());
        keptHeights.reserve(heights.size());

        for (size_t i = 0; i < vertices.size(); ++i) {
            bool isEndpoint = (i == 0 || i == vertices.size() - 1);
            if (!isEndpoint && insideConstraintRings(vertices[i].x, vertices[i].y, rings))
                continue;

            keptVertices.push_back(vertices[i]);
            keptHeights.push_back(heights[i]);
        }

        vertices.swap(keptVertices);
        heights.swap(keptHeights);
    }

    // Height of the closest point on a border loop. Used to put a terrain-following constraint
    // crossing back onto the terrain, so it must be given the border before the vertices inside
    // constraint areas are dropped from it.
    inline bool borderHeightAt(
        const std::vector<CDT::V2d<float> > &vertices,
        const std::vector<float> &heights,
        float x, float y,
        float &height)
    {
        if (vertices.size() < 2 || heights.size() < vertices.size()) return false;

        double bestDistanceSq = DBL_MAX;
        for (size_t edgeIndex = 0; edgeIndex < vertices.size(); ++edgeIndex) {
            size_t nextIndex = (edgeIndex + 1) % vertices.size();
            double dx = (double)vertices[nextIndex].x - (double)vertices[edgeIndex].x;
            double dy = (double)vertices[nextIndex].y - (double)vertices[edgeIndex].y;
            double lengthSq = dx * dx + dy * dy;
            double t = lengthSq > 0.0
                ? (((double)x - vertices[edgeIndex].x) * dx +
                   ((double)y - vertices[edgeIndex].y) * dy) / lengthSq
                : 0.0;
            t = std::max(0.0, std::min(1.0, t));
            double offsetX = (double)x - ((double)vertices[edgeIndex].x + t * dx);
            double offsetY = (double)y - ((double)vertices[edgeIndex].y + t * dy);
            double distanceSq = offsetX * offsetX + offsetY * offsetY;
            if (distanceSq < bestDistanceSq) {
                bestDistanceSq = distanceSq;
                height = (float)(heights[edgeIndex] * (1.0 - t) + heights[nextIndex] * t);
            }
        }

        return bestDistanceSq < DBL_MAX;
    }

    // removeBorderVerticesInConstraints() keeps each border's end vertices even inside a
    // constraint area. They carry the plain terrain height, while the area's own ring and its
    // border crossings carry the shape file's relative height, so a water area got +0.5 m
    // spikes at the tile corners. Give them the relative height of the area that wins at the
    // point (the one listed last), as the neighbouring tiles do for the same shared vertex.
    inline void applyRelativeHeightToBorderVerticesInConstraints(
        const std::vector<CDT::V2d<float> > &vertices,
        std::vector<float> &heights,
        const std::vector<std::vector<osg::Vec2> > &rings,
        const std::vector<std::vector<std::vector<osg::Vec2> > > &groupRings,
        const std::vector<osg::Vec4> &groupBounds,
        const std::vector<float> &groupRelativeHeights)
    {
        if (rings.empty()) return;

        for (size_t i = 0; i < vertices.size() && i < heights.size(); ++i) {
            if (!insideConstraintRings(vertices[i].x, vertices[i].y, rings)) continue;

            int group = constraintGroupForPoint(vertices[i].x, vertices[i].y, groupRings, groupBounds);
            if (group >= 0 && (size_t)group < groupRelativeHeights.size())
                heights[i] += groupRelativeHeights[group];
        }
    }

    // A terrain-following constraint crossing exists twice, as a constraint vertex and as the
    // border vertex inserted below, and the merge later keeps the constraint one. Both therefore
    // have to be moved onto the terrain here.
    inline void applyTerrainHeightToBorderCrossings(
        std::vector<osg::Vec3> &crossings,
        const std::vector<bool> &followTerrain,
        const std::vector<float> &relativeHeights,
        const std::vector<CDT::V2d<float> > &terrainVertices,
        const std::vector<float> &terrainHeights,
        const std::vector<CDT::V2d<float> > &constraintVertices,
        std::vector<float> &constraintHeights)
    {
        for (size_t crossingIndex = 0; crossingIndex < crossings.size(); ++crossingIndex) {
            if (crossingIndex >= followTerrain.size() || !followTerrain[crossingIndex]) continue;

            osg::Vec3 &crossing = crossings[crossingIndex];
            float height = crossing.z();
            if (!borderHeightAt(terrainVertices, terrainHeights, crossing.x(), crossing.y(), height)) continue;

            // The terrain height replaces the clipped one, which already carried the offset.
            if (crossingIndex < relativeHeights.size()) height += relativeHeights[crossingIndex];

            crossing.z() = height;

            // The same crossing can appear on two clipped arcs of the ring, so patch them all.
            for (size_t v = 0; v < constraintVertices.size() && v < constraintHeights.size(); ++v) {
                if (constraintVertices[v].x == crossing.x() && constraintVertices[v].y == crossing.y())
                    constraintHeights[v] = height;
            }
        }
    }

    inline void insertConstraintBorderCrossings(
        std::vector<CDT::V2d<float> > &vertices,
        std::vector<float> &heights,
        const std::vector<osg::Vec3> &crossings)
    {
        if (vertices.size() < 2 || heights.size() < vertices.size()) return;

        for (size_t crossingIndex = 0; crossingIndex < crossings.size(); ++crossingIndex) {
            const osg::Vec3 &crossing = crossings[crossingIndex];

            bool foundExisting = false;
            for (size_t vertexIndex = 0; vertexIndex < vertices.size(); ++vertexIndex) {
                if (vertices[vertexIndex].x == crossing.x() && vertices[vertexIndex].y == crossing.y()) {
                    heights[vertexIndex] = crossing.z();
                    foundExisting = true;
                    break;
                }
            }
            if (foundExisting) continue;

            size_t bestEdge = 0;
            double bestDistanceSq = DBL_MAX;
            for (size_t edgeIndex = 0; edgeIndex < vertices.size(); ++edgeIndex) {
                size_t nextIndex = (edgeIndex + 1) % vertices.size();
                double dx = (double)vertices[nextIndex].x - (double)vertices[edgeIndex].x;
                double dy = (double)vertices[nextIndex].y - (double)vertices[edgeIndex].y;
                double lengthSq = dx * dx + dy * dy;
                double t = lengthSq > 0.0
                    ? (((double)crossing.x() - vertices[edgeIndex].x) * dx +
                       ((double)crossing.y() - vertices[edgeIndex].y) * dy) / lengthSq
                    : 0.0;
                t = std::max(0.0, std::min(1.0, t));
                double offsetX = (double)crossing.x() - ((double)vertices[edgeIndex].x + t * dx);
                double offsetY = (double)crossing.y() - ((double)vertices[edgeIndex].y + t * dy);
                double distanceSq = offsetX * offsetX + offsetY * offsetY;
                if (distanceSq < bestDistanceSq) {
                    bestDistanceSq = distanceSq;
                    bestEdge = edgeIndex;
                }
            }

            vertices.insert(vertices.begin() + bestEdge + 1, CDT::V2d<float>(crossing.x(), crossing.y()));
            heights.insert(heights.begin() + bestEdge + 1, crossing.z());
        }
    }

    // Position of a border vertex along the perimeter of the grid rectangle
    // [minC,maxC]x[minR,maxR], measured in grid units counter-clockwise from the lower left corner.
    inline float ringPerimeterPosition(
        unsigned int r, unsigned int c,
        unsigned int minC, unsigned int maxC,
        unsigned int minR, unsigned int maxR)
    {
        float w = float(maxC - minC);
        float h = float(maxR - minR);
        if (r == minR) return float(c - minC);
        if (c == maxC) return w + float(r - minR);
        if (r == maxR) return w + h + float(maxC - c);
        return 2.0f * w + h + float(maxR - r);
    }

    // Builds the fallback grid mesh using the Ramer-Douglas-Peucker reduced borders instead of the
    // full border rows/columns: the interior keeps the regular grid, and the band between the
    // reduced outer ring and the first interior ring is stitched by walking both rings in
    // perimeter order. Vertices are compacted so the dropped border vertices leave no orphans
    // behind (the simplifier would choke on protected points that no triangle references).
    // The kept outer ring vertices are reported in outProtectedPoints.
    // Returns false when the grid is too small to have an interior ring.
    inline bool buildReducedBorderGrid(
        const osg::Vec3Array &gridVertices,
        unsigned int numColumns, unsigned int numRows,
        const std::vector<unsigned int> &bottomColumns,
        const std::vector<unsigned int> &rightRows,
        const std::vector<unsigned int> &topColumns,
        const std::vector<unsigned int> &leftRows,
        osg::Vec3Array &outVertices,
        std::vector<GLuint> &outTriangles,
        osgUtil::Simplifier::IndexList &outProtectedPoints)
    {
        if (numColumns < 4 || numRows < 4) return false;
        if (gridVertices.size() < size_t(numColumns) * size_t(numRows)) return false;

        const unsigned int minC = 1, maxC = numColumns - 2;
        const unsigned int minR = 1, maxR = numRows - 2;

        std::vector<int> remap(gridVertices.size(), -1);
        outVertices.reserve(gridVertices.size());
        auto addVertex = [&](unsigned int gridIdx) -> GLuint {
            int &mapped = remap[gridIdx];
            if (mapped < 0) {
                mapped = (int)outVertices.size();
                outVertices.push_back(gridVertices[gridIdx]);
            }
            return (GLuint)mapped;
        };

        // Outer ring, counter-clockwise from the lower left corner. The four corners are added
        // explicitly so the ring stays closed even if a reduced border list dropped an endpoint.
        std::vector<GLuint> outerRing;
        std::vector<float> outerT;
        float outerPerimeter = 2.0f * float((numColumns - 1) + (numRows - 1));
        auto addOuter = [&](unsigned int r, unsigned int c) {
            outerRing.push_back(addVertex(r * numColumns + c));
            outerT.push_back(ringPerimeterPosition(r, c, 0, numColumns - 1, 0, numRows - 1) / outerPerimeter);
        };

        addOuter(0, 0);
        for (size_t i = 0; i < bottomColumns.size(); ++i) {
            unsigned int c = bottomColumns[i];
            if (c > 0 && c < numColumns - 1) addOuter(0, c);
        }
        addOuter(0, numColumns - 1);
        for (size_t i = 0; i < rightRows.size(); ++i) {
            unsigned int r = rightRows[i];
            if (r > 0 && r < numRows - 1) addOuter(r, numColumns - 1);
        }
        addOuter(numRows - 1, numColumns - 1);
        for (size_t i = topColumns.size(); i > 0; --i) {
            unsigned int c = topColumns[i - 1];
            if (c > 0 && c < numColumns - 1) addOuter(numRows - 1, c);
        }
        addOuter(numRows - 1, 0);
        for (size_t i = leftRows.size(); i > 0; --i) {
            unsigned int r = leftRows[i - 1];
            if (r > 0 && r < numRows - 1) addOuter(r, 0);
        }

        // Inner ring: the complete first interior rectangle, same orientation and start corner.
        std::vector<GLuint> innerRing;
        std::vector<float> innerT;
        float innerPerimeter = 2.0f * float((maxC - minC) + (maxR - minR));
        auto addInner = [&](unsigned int r, unsigned int c) {
            innerRing.push_back(addVertex(r * numColumns + c));
            innerT.push_back(ringPerimeterPosition(r, c, minC, maxC, minR, maxR) / innerPerimeter);
        };

        for (unsigned int c = minC; c <= maxC; ++c) addInner(minR, c);
        for (unsigned int r = minR + 1; r <= maxR; ++r) addInner(r, maxC);
        for (unsigned int c = maxC; c > minC; --c) addInner(maxR, c - 1);
        for (unsigned int r = maxR; r > minR + 1; --r) addInner(r - 1, minC);

        if (outerRing.size() < 3 || innerRing.size() < 3) return false;

        // Regular grid over the interior, keeping the original shortest-diagonal choice.
        for (unsigned int r = minR; r < maxR; ++r) {
            for (unsigned int c = minC; c < maxC; ++c) {
                unsigned int i00 = r * numColumns + c;
                unsigned int i10 = r * numColumns + c + 1;
                unsigned int i01 = (r + 1) * numColumns + c;
                unsigned int i11 = (r + 1) * numColumns + c + 1;

                float diff_00_11 = fabsf(gridVertices[i00].z() - gridVertices[i11].z());
                float diff_01_10 = fabsf(gridVertices[i01].z() - gridVertices[i10].z());

                GLuint v00 = addVertex(i00);
                GLuint v10 = addVertex(i10);
                GLuint v01 = addVertex(i01);
                GLuint v11 = addVertex(i11);

                if (diff_00_11 < diff_01_10) {
                    outTriangles.push_back(v00); outTriangles.push_back(v10); outTriangles.push_back(v11);
                    outTriangles.push_back(v00); outTriangles.push_back(v11); outTriangles.push_back(v01);
                }
                else {
                    outTriangles.push_back(v01); outTriangles.push_back(v00); outTriangles.push_back(v10);
                    outTriangles.push_back(v01); outTriangles.push_back(v10); outTriangles.push_back(v11);
                }
            }
        }

        // Stitch the band between the two rings, always advancing the ring whose next vertex comes
        // first along the shared perimeter parameter.
        size_t numOuter = outerRing.size();
        size_t numInner = innerRing.size();
        size_t oi = 0, ii = 0;
        while (oi < numOuter || ii < numInner) {
            bool advanceOuter;
            if (oi >= numOuter) {
                advanceOuter = false;
            }
            else if (ii >= numInner) {
                advanceOuter = true;
            }
            else {
                float nextOuter = (oi + 1 < numOuter) ? outerT[oi + 1] : 1.0f;
                float nextInner = (ii + 1 < numInner) ? innerT[ii + 1] : 1.0f;
                advanceOuter = (nextOuter <= nextInner);
            }

            if (advanceOuter) {
                outTriangles.push_back(outerRing[oi]);
                outTriangles.push_back(outerRing[(oi + 1) % numOuter]);
                outTriangles.push_back(innerRing[ii % numInner]);
                ++oi;
            }
            else {
                outTriangles.push_back(outerRing[oi % numOuter]);
                outTriangles.push_back(innerRing[(ii + 1) % numInner]);
                outTriangles.push_back(innerRing[ii % numInner]);
                ++ii;
            }
        }

        outProtectedPoints.insert(outProtectedPoints.end(), outerRing.begin(), outerRing.end());

        return true;
    }
}

osg::Node* DestinationTile::createPolygonal()
{
    log(osg::INFO,"--------- DestinationTile::createPolygonal() ------------- ");

    const osg::EllipsoidModel* et = _dataSet->getEllipsoidModel();
    bool mapLatLongsToXYZ = _dataSet->mapLatLongsToXYZ();
    bool useLocalToTileTransform = _dataSet->getUseLocalTileTransform();

    osg::ref_ptr<osg::HeightField> grid = 0;
    
    if (_terrain.valid() && _terrain->_heightField.valid())
    {
        log(osg::INFO,"--- Have terrain build tile ----");
        grid = _terrain->_heightField.get();
    }
    else
    {
        unsigned int minimumSize = 4;
        unsigned int numColumns = minimumSize;
        unsigned int numRows = minimumSize;
        
        if (mapLatLongsToXYZ)
        {
            float longitude_range = (_extents.xMax()-_extents.xMin());
            float latitude_range = (_extents.yMax()-_extents.yMin());
            
            if (longitude_range>45.0) numColumns = (unsigned int)ceilf((float)numColumns*sqrtf(longitude_range/45.0));
            if (latitude_range>45.0) numRows = (unsigned int)ceilf((float)numRows*sqrtf(latitude_range/45.0));
            
            log(osg::INFO,"numColumns = %d numRows=%d",numColumns,numRows);
        }
        else
        {
            float ratio_y_over_x = (_extents.yMax()-_extents.yMin())/(_extents.xMax()-_extents.xMin());
            if (ratio_y_over_x > 1.2) numRows = (unsigned int)ceilf((float)numRows*ratio_y_over_x);
            else if (ratio_y_over_x < 0.8) numColumns = (unsigned int)ceilf((float)numColumns/ratio_y_over_x);
        }

        grid = new osg::HeightField;
        grid->allocate(numColumns,numRows);
        grid->setOrigin(osg::Vec3(_extents.xMin(),_extents.yMin(),0.0f));
        grid->setXInterval(double(_extents.xMax()-_extents.xMin())/double(numColumns-1));
        grid->setYInterval(double(_extents.yMax()-_extents.yMin())/double(numRows-1));
        
        if (!_terrain) _terrain = new DestinationData(_dataSet);

        // Save size for any flat raster created, to avoid default 8x8, to avoid t-vertices
        if (_terrain->_dataSet->_flatNumCols == 0)
            _terrain->_dataSet->_flatNumCols = numColumns;
        if (_terrain->_dataSet->_flatNumRows == 0)
            _terrain->_dataSet->_flatNumRows = numRows;

        _terrain->_heightField = grid;
    }

    if (!grid)
    {
        log(osg::INFO,"**** No terrain to build tile from use flat terrain fallback ****");
        
        return 0;
    }

    bool createSkirt = true;
    float skirtRatio = _dataSet->getSkirtRatio();
    if (skirtRatio == 0.0f)
        createSkirt = false;

    // compute sizes.
    unsigned int numColumns = grid->getNumColumns();
    unsigned int numRows = grid->getNumRows();
    unsigned int origNumVertices = numColumns*numRows;
    unsigned int numVertices = origNumVertices;


    // create the geometry.
    osg::Geometry* geometry = new osg::Geometry;
    
    osg::Vec3Array& v = *(new osg::Vec3Array(numVertices));

    // Keep a vertex array with all vertices (no simplified borders) in case Delaunay fails and we need regular
    osg::ref_ptr<osg::Vec3Array> origVertices = new osg::Vec3Array();

    _localToWorld.makeIdentity();
    _worldToLocal.makeIdentity();
    osg::Vec3 skirtVector(0.0f,0.0f,0.0f);

    
    osg::Vec3 center_position(0.0f,0.0f,0.0f);
    osg::Vec3 center_normal(0.0f,0.0f,1.0f);
    osg::Vec3 transformed_center_normal(0.0f,0.0f,1.0f);
    double globe_radius = et ? et->getRadiusPolar() : 1.0;
    float skirtLength = _extents.radius()*skirtRatio;

    bool useClusterCullingCallback = mapLatLongsToXYZ;

    if (useLocalToTileTransform)
    {
        if (mapLatLongsToXYZ)
        {
            double midLong = grid->getOrigin().x()+grid->getXInterval()*((double)(numColumns-1))*0.5;
            double midLat = grid->getOrigin().y()+grid->getYInterval()*((double)(numRows-1))*0.5;
            double midZ = grid->getOrigin().z();
            et->computeLocalToWorldTransformFromLatLongHeight(osg::DegreesToRadians(midLat),osg::DegreesToRadians(midLong),midZ,_localToWorld);
            
            double minLong = grid->getOrigin().x();
            double minLat = grid->getOrigin().y();

            double minX,minY,minZ;
            et->convertLatLongHeightToXYZ(osg::DegreesToRadians(minLat),osg::DegreesToRadians(minLong),midZ, minX,minY,minZ);
            
            double midX,midY;
            et->convertLatLongHeightToXYZ(osg::DegreesToRadians(midLat),osg::DegreesToRadians(midLong),midZ, midX,midY,midZ);
            
            double length = sqrt((midX-minX)*(midX-minX) + (midY-minY)*(midY-minY));
            
            skirtLength = length*skirtRatio;
            skirtVector.set(0.0f,0.0f,-skirtLength);
            
            center_normal.set(midX,midY,midZ);
            center_normal.normalize();
            
            _worldToLocal.invert(_localToWorld);
            
            center_position = computeLocalPosition(_worldToLocal,midX,midY,midZ);
            transformed_center_normal = osg::Matrixd::transform3x3(_localToWorld,center_normal);
            
        }
        else
        {
            double midX = grid->getOrigin().x()+grid->getXInterval()*((double)(numColumns-1))*0.5;
            double midY = grid->getOrigin().y()+grid->getYInterval()*((double)(numRows-1))*0.5;
            double midZ = grid->getOrigin().z();
            // Use a tile origin that a float holds exactly. Matrices are often stored as floats (OpenFlight matrix
            // records, osg::Matrixf), which would otherwise move the whole tile, e.g. 0.18 m at UTM northings around
            // 6.5e6 where floats have a spacing of 0.5 m. The local vertices are computed from this origin.
            midX = (double)(float)midX;
            midY = (double)(float)midY;
            midZ = (double)(float)midZ;
            _localToWorld.makeTranslate(midX,midY,midZ);
            _worldToLocal.invert(_localToWorld);
            
            skirtVector.set(0.0f,0.0f,-skirtLength);
        }
        
    }
    else if (mapLatLongsToXYZ)
    {
        // no local to tile transform + mapping from lat+longs to XYZ so we need to use
        // a rotatated skirt vector - use the gravity vector.
        double midLong = grid->getOrigin().x()+grid->getXInterval()*((double)(numColumns-1))*0.5;
        double midLat = grid->getOrigin().y()+grid->getYInterval()*((double)(numRows-1))*0.5;
        double midZ = grid->getOrigin().z();
        double X,Y,Z;
        et->convertLatLongHeightToXYZ(osg::DegreesToRadians(midLat),osg::DegreesToRadians(midLong),midZ,X,Y,Z);
        osg::Vec3 gravitationVector = et->computeLocalUpVector(X,Y,Z);
        gravitationVector.normalize();
        skirtVector = gravitationVector * skirtLength;
    }
    else
    {
        skirtVector.set(0.0f,0.0f,-skirtLength);
    }
    
    bool delaunaySucceeded = false;
    double maximumError = 0.0;
    double currentError = FLT_MAX;
    osg::ref_ptr<osg::Vec3Array> triangulatedVertices;
    std::vector<unsigned int> simplifiedBottomColumns;
    std::vector<unsigned int> simplifiedRightRows;
    std::vector<unsigned int> simplifiedTopRows;
    std::vector<unsigned int> simplifiedLeftRows;
    unsigned int batchSize;
    float batchMaxDist2;

    bool regular = _dataSet->getRegular();
    if (!regular) {
        maximumError = _dataSet->getMaximumError() * pow(2.0, _dataSet->getMaximumNumOfLevels() - _level - 1);
        batchSize = _dataSet->getBatchSize();
        if (batchSize == 0) {
          batchSize = std::max<unsigned int>(1, grid->getNumColumns() * grid->getNumRows() * BATCH_SIZE_FACTOR);
        }
        batchMaxDist2 = _dataSet->getBatchMaxDist2();
        if (batchMaxDist2 == 0.0f) {
            float tileWidth = grid->getNumColumns() * grid->getXInterval();
            float tileHeight = grid->getNumRows() * grid->getYInterval();
            batchMaxDist2 = tileWidth * BATCH_MAX_DIST_WIDTH_FACTOR * tileHeight * BATCH_MAX_DIST_WIDTH_FACTOR;
        }

        // Simplify border vertices
        if (maximumError > 0.0) {
            RamerDouglasPeucker::simplifyBorderVertices(
                grid, numColumns, numRows,
                simplifiedBottomColumns, simplifiedRightRows,
                simplifiedTopRows, simplifiedLeftRows,
                static_cast<float>(maximumError / 2.0)
            );

            // Make sure it's not too sparse (would cause normal shading problems) by ensuring max 1/5 of the distance between points
            densifyBorderIndices(simplifiedBottomColumns, numColumns, 5);
            densifyBorderIndices(simplifiedRightRows, numRows, 5);
            densifyBorderIndices(simplifiedTopRows, numColumns, 5);
            densifyBorderIndices(simplifiedLeftRows, numRows, 5);
        }
    }

    unsigned int vi = 0;
    unsigned int r, c;

    // populate the vertex/normal/texcoord arrays from the grid.
    double orig_X = _extents.xMin();
    double orig_Y = _extents.yMin();
    double orig_Z = 0.0;

    double delta_X = double(_extents.xMax() - _extents.xMin()) / double(numColumns - 1);
    double delta_Y = double(_extents.yMax() - _extents.yMin()) / double(numRows - 1);

    float min_dot_product = 1.0f;
    float max_cluster_culling_height = 0.0f;
    float max_cluster_culling_radius = 0.0f;

    // Collect border vertices to use as Delaunay constraints
    std::vector<CDT::V2d<float> > bottomBorderVertices;
    std::vector<CDT::V2d<float> > topBorderVertices;
    std::vector<CDT::V2d<float> > leftBorderVertices;
    std::vector<CDT::V2d<float> > rightBorderVertices;

    // Separate border height vectors, since CDT is 2D
    std::vector<float> bottomBorderHeights;
    std::vector<float> topBorderHeights;
    std::vector<float> leftBorderHeights;
    std::vector<float> rightBorderHeights;

    for (r = 0; r < numRows; ++r)
    {
        for (c = 0; c < numColumns; ++c)
        {
            VPB_DETAIL_TIME_DECL(startTime);

            double X = orig_X + delta_X * (double)c;
            double Y = orig_Y + delta_Y * (double)r;
            double Z = orig_Z + grid->getHeight(c, r);
            if (std::isnan(Z))
                Z = 0.0;

            double height = Z;

            VPB_DETAIL_TIME_ADD("extract XYZ", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            if (mapLatLongsToXYZ)
            {
                et->convertLatLongHeightToXYZ(osg::DegreesToRadians(Y), osg::DegreesToRadians(X), Z,
                X, Y, Z);
            }

            VPB_DETAIL_TIME_ADD("convertLatLongHeightToXYZ", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            osg::Vec3d pos(X, Y, Z);
            if (useLocalToTileTransform)
                pos = computeLocalPosition(_worldToLocal, pos);

            VPB_DETAIL_TIME_ADD("computeLocalPosition", startTime);
            VPB_DETAIL_TIME_RESET(startTime);

            // Keep a vertex array with all vertices (no simplified borders) in case Delaunay fails and we need regular
            origVertices->push_back(pos);

            VPB_DETAIL_TIME_ADD("push to origVertices", startTime);

            if (maximumError > 0.0) {
                VPB_DETAIL_TIME_RESET(startTime);

                // Skip already simplified border vertices
                if (r == 0 && !simplifiedBottomColumns.empty() && std::find(simplifiedBottomColumns.begin(), simplifiedBottomColumns.end(), c) == simplifiedBottomColumns.end())
                    continue;
                if (r == numRows - 1 && !simplifiedTopRows.empty() && std::find(simplifiedTopRows.begin(), simplifiedTopRows.end(), c) == simplifiedTopRows.end())
                    continue;
                if (c == 0 && !simplifiedLeftRows.empty() && std::find(simplifiedLeftRows.begin(), simplifiedLeftRows.end(), r) == simplifiedLeftRows.end())
                    continue;
                if (c == numColumns - 1 && !simplifiedRightRows.empty() && std::find(simplifiedRightRows.begin(), simplifiedRightRows.end(), r) == simplifiedRightRows.end())
                    continue;

                VPB_DETAIL_TIME_ADD("skip borders", startTime);
                VPB_DETAIL_TIME_RESET(startTime);

                // Collect border vertices to use as Delaunay constraints
                bool isBorder = false;
                if (r == 0) {
                    bottomBorderVertices.push_back(CDT::V2d<float>(pos.x(), pos.y()));
                    bottomBorderHeights.push_back(pos.z());
                    isBorder = true;
                }
                else if (r == numRows - 1) {
                    topBorderVertices.push_back(CDT::V2d<float>(pos.x(), pos.y()));
                    topBorderHeights.push_back(pos.z());
                    isBorder = true;
                }
                else if (c == 0) {
                    leftBorderVertices.push_back(CDT::V2d<float>(pos.x(), pos.y()));
                    leftBorderHeights.push_back(pos.z());
                    isBorder = true;
                }
                else if (c == numColumns - 1) {
                    rightBorderVertices.push_back(CDT::V2d<float>(pos.x(), pos.y()));
                    rightBorderHeights.push_back(pos.z());
                    isBorder = true;
                }

                VPB_DETAIL_TIME_ADD("add borders", startTime);

                if (isBorder) {
                    continue;
                }
            }

            VPB_DETAIL_TIME_RESET(startTime);

            v[vi] = pos;

            VPB_DETAIL_TIME_ADD("set pos", startTime);

            if (useClusterCullingCallback)
            {
                VPB_DETAIL_TIME_RESET(startTime);

                osg::Vec3 dv = v[vi] - center_position;
                double d = sqrt(dv.x()*dv.x() + dv.y()*dv.y() + dv.z()*dv.z());
                double theta = acos(globe_radius / (globe_radius + fabs(height)));
                double phi = 2.0 * asin(d*0.5 / globe_radius); // d/globe_radius;
                double beta = theta + phi;
                double cutoff = osg::PI_2 - 0.1;
                //log(osg::INFO,"theta="<<theta<<"\tphi="<<phi<<" beta "<<beta);
                if (phi < cutoff && beta < cutoff)
                {

                    float local_dot_product = -sin(theta + phi);
                    float local_m = globe_radius * (1.0 / cos(theta + phi) - 1.0);
                    float local_radius = static_cast<float>(globe_radius * tan(beta)); // beta*globe_radius;
                    min_dot_product = osg::minimum(min_dot_product, local_dot_product);
                    max_cluster_culling_height = osg::maximum(max_cluster_culling_height, local_m);
                    max_cluster_culling_radius = osg::maximum(max_cluster_culling_radius, local_radius);
                }
                else
                {
                    //log(osg::INFO,"Turning off cluster culling for wrap around tile.");
                    useClusterCullingCallback = false;
                }

            VPB_DETAIL_TIME_ADD("cluster", startTime);
            }

            //t[vi].x() = (c==numColumns-1)? 1.0f : (float)(c)/(float)(numColumns-1);
            //t[vi].y() = (r==numRows-1)? 1.0f : (float)(r)/(float)(numRows-1);

            ++vi;

        }
    }
    
    //osg::Timer_t startTime = osg::Timer::instance()->tick();

    // Resize to number of vertices after border simplifcation
    if (vi < numVertices) {
        numVertices = vi;
        (&v)->resize(numVertices);
    }

    //addDebugTime("resize", startTime);
    //startTime = osg::Timer::instance()->tick();

    osg::StateSet* stateset = createStateSet();
    if (!stateset && _defaultTexture.valid()) {
        // Completely non-filled but we have default image, repeat it correctly
        stateset = createDefaultGeometryAndStateSet(geometry);
    }

    if (stateset)
    {
        geometry->setStateSet(stateset);
    }

    //addDebugTime("stateset", startTime);
    //startTime = osg::Timer::instance()->tick();

    // Shape-file constraint rings in this tile's local coordinate system. Declared here (rather
    // than inside the !regular block) so both the Delaunay path and the fallback grid path can
    // classify constraint-interior triangles. Stays empty for regular tiles.
    std::vector<std::vector<osg::Vec2> > localConstraintRings;

    // Triangle index lists filled by whichever mesh-building path runs below, split by whether
    // each triangle's centroid falls inside a shape-file constraint area. After the shared mesh
    // (vertices/normals/tex-coords/curtains) is finalized these are used to move the
    // constraint-interior triangles into their own named Geode so they survive .osg export.
    std::vector<GLuint> terrainTriangleIndices;
    std::vector<GLuint> constraintTriangleIndices;

    // Border points the simplifier must not move (it would open cracks against neighboring tiles).
    // Only used by the fallback grid path, which is the only one that gets simplified.
    osgUtil::Simplifier::IndexList pointsToProtectDuringSimplification;

    // One entry per constraint shape file contributing rings to this tile: the shape file's
    // simple file name, its rings in tile-local coordinates, and the triangle indices whose
    // centroid falls inside those rings. Each non-empty group becomes its own Geode named after
    // the shape file so individual constraints can be located after export.
    std::vector<std::string> constraintGroupNames;
    std::vector<std::vector<std::vector<osg::Vec2> > > constraintGroupRings;
    std::vector<osg::Vec4> constraintGroupBounds;
    std::vector<std::vector<GLuint> > constraintGroupTriangles;
    // Each group's shape file relative height (RelativeHeight in the --constraints file).
    std::vector<float> constraintGroupRelativeHeights;
    // Position of each group's shape file in the --constraints file, used to restore that order below.
    std::vector<int> constraintGroupOrder;

    if (!regular) {
        // Constraints from shape files in best level. The world-space rings are built and
        // cached once per shape file (sampling elevation from all sources at the highest
        // resolution), then clipped and transformed to this tile here.
        std::vector<CDT::V2d<float> > constraintVertices;
        CDT::EdgeVec constraintEdges;
        std::vector<float> constraintHeights;
        std::vector<osg::Vec3> constraintBorderCrossings;
        std::vector<bool> constraintBorderCrossingsFollowTerrain;
        std::vector<float> constraintBorderCrossingsRelativeHeight;
        ConstraintRings constraintRings;
        if (_models.valid()) {
            for (ModelList::iterator itr = _models->_shapeFiles.begin();
                itr != _models->_shapeFiles.end();
                ++itr)
            {
                osg::Node::DescriptionList &descriptions = (*itr)->getDescriptions();
                bool isConstraint = false;
                bool allLevels = false;
                bool lateral = false;
                float relativeHeight = 0.0f;
                int order = 0;
                std::string lineShapeFile;
                for (osg::Node::DescriptionList::iterator ditr = descriptions.begin(); ditr != descriptions.end(); ++ditr) {
                    if (*ditr == "CONSTRAINT") {
                        isConstraint = true;
                    }
                    else if (*ditr == "AllLevels") {
                        allLevels = true;
                    }
                    else if (*ditr == "Lateral") {
                        lateral = true;
                    }
                    else if (ditr->compare(0, 15, "RelativeHeight ") == 0) {
                        relativeHeight = (float)atof(ditr->c_str() + 15);
                    }
                    else if (ditr->compare(0, 16, "ConstraintOrder ") == 0) {
                        order = atoi(ditr->c_str() + 16);
                    }
                    else if (ditr->compare(0, 14, "LineShapeFile ") == 0) {
                        lineShapeFile = ditr->substr(14);
                    }
                }
                if (isConstraint && (allLevels || _level == _dataSet->getEffectiveMaximumLevel())) {
                    const ConstraintRings &rings = _dataSet->getConstraintRings(itr->get(), _cs.get(), lateral, lineShapeFile);
                    buildTileConstraints(
                        rings, _extents, et, mapLatLongsToXYZ, useLocalToTileTransform, _worldToLocal,
                        constraintVertices, constraintEdges, constraintHeights, relativeHeight,
                        &constraintBorderCrossings,
                        &_dataSet->getConstraintRingsHaveOwnZ(itr->get()),
                        &constraintBorderCrossingsFollowTerrain
                    );

                    // Crossings just appended belong to this shape file, so they carry its offset.
                    constraintBorderCrossingsRelativeHeight.resize(constraintBorderCrossings.size(), relativeHeight);
                    // Rings in constraintRings exclude height samples inside them (and border vertices),
                    // so leave them out if the interiors should be sampled
                    if (!_dataSet->getSampleConstraintInteriors())
                        constraintRings.insert(constraintRings.end(), rings.begin(), rings.end());

                    // Keep this shape file's rings as a separate group (in tile-local coords) so
                    // its interior triangles can be collected into a Geode named after the file.
                    std::vector<std::vector<osg::Vec2> > groupRings;
                    buildTileConstraintRingsLocal(
                        rings, _extents, et, mapLatLongsToXYZ, useLocalToTileTransform, _worldToLocal, groupRings
                    );
                    if (!groupRings.empty()) {
                        constraintGroupNames.push_back(osgDB::getSimpleFileName((*itr)->getName()));
                        constraintGroupRings.push_back(groupRings);
                        constraintGroupBounds.push_back(ringsBounds(groupRings));
                        constraintGroupTriangles.push_back(std::vector<GLuint>());
                        constraintGroupRelativeHeights.push_back(relativeHeight);
                        constraintGroupOrder.push_back(order);
                    }
                }
            }
        }

        // Shape files reach us in source graph order, which is sorted by resolution and says
        // nothing about the constraints file. Re-sort the groups by their listed position so
        // that, where two constraint areas overlap, the one listed last wins (the interior
        // triangles go to its Geode) - see constraintGroupForPoint().
        if (constraintGroupOrder.size() > 1) {
            std::vector<size_t> permutation(constraintGroupOrder.size());
            for (size_t g = 0; g < permutation.size(); ++g) permutation[g] = g;
            std::stable_sort(permutation.begin(), permutation.end(),
                [&constraintGroupOrder](size_t a, size_t b) { return constraintGroupOrder[a] < constraintGroupOrder[b]; });

            std::vector<std::string> sortedNames;
            std::vector<std::vector<std::vector<osg::Vec2> > > sortedRings;
            std::vector<osg::Vec4> sortedBounds;
            std::vector<float> sortedRelativeHeights;
            sortedNames.reserve(permutation.size());
            sortedRings.reserve(permutation.size());
            sortedBounds.reserve(permutation.size());
            for (size_t g = 0; g < permutation.size(); ++g) {
                sortedNames.push_back(constraintGroupNames[permutation[g]]);
                sortedRings.push_back(constraintGroupRings[permutation[g]]);
                sortedBounds.push_back(constraintGroupBounds[permutation[g]]);
                sortedRelativeHeights.push_back(constraintGroupRelativeHeights[permutation[g]]);
            }
            constraintGroupNames.swap(sortedNames);
            constraintGroupRings.swap(sortedRings);
            constraintGroupBounds.swap(sortedBounds);
            constraintGroupRelativeHeights.swap(sortedRelativeHeights);
        }

        // Transform the shape-file constraint rings into this tile's local coordinate system so
        // the worst-point search can skip height-field samples that fall inside a constraint
        // area. The tile border constraints are deliberately not part of constraintRings, so
        // they are never excluded here.
        buildTileConstraintRingsLocal(
            constraintRings, _extents, et, mapLatLongsToXYZ, useLocalToTileTransform, _worldToLocal,
            localConstraintRings
        );

        // Reverse top and left vertices to make total border vertices consecutive counter-clockwise from lower left
        std::reverse(topBorderVertices.begin(), topBorderVertices.end());
        std::reverse(leftBorderVertices.begin(), leftBorderVertices.end());
        std::reverse(topBorderHeights.begin(), topBorderHeights.end());
        std::reverse(leftBorderHeights.begin(), leftBorderHeights.end());

        // The complete border, kept before the vertices inside constraint areas are dropped from
        // it, so a terrain-following constraint crossing can still read the terrain at its position.
        std::vector<CDT::V2d<float> > terrainBorderVertices;
        std::vector<float> terrainBorderHeights;
        terrainBorderVertices.insert(terrainBorderVertices.end(), bottomBorderVertices.begin(), bottomBorderVertices.end());
        terrainBorderVertices.insert(terrainBorderVertices.end(), rightBorderVertices.begin(), rightBorderVertices.end());
        terrainBorderVertices.insert(terrainBorderVertices.end(), topBorderVertices.begin(), topBorderVertices.end());
        terrainBorderVertices.insert(terrainBorderVertices.end(), leftBorderVertices.begin(), leftBorderVertices.end());
        terrainBorderHeights.insert(terrainBorderHeights.end(), bottomBorderHeights.begin(), bottomBorderHeights.end());
        terrainBorderHeights.insert(terrainBorderHeights.end(), rightBorderHeights.begin(), rightBorderHeights.end());
        terrainBorderHeights.insert(terrainBorderHeights.end(), topBorderHeights.begin(), topBorderHeights.end());
        terrainBorderHeights.insert(terrainBorderHeights.end(), leftBorderHeights.begin(), leftBorderHeights.end());

        // Exclude border vertices that fall inside a constraint area (keeping each border's
        // first and last vertex so the tile outline stays connected at the corners), dropping
        // the aligned heights as well. Uses the same nonzero-winding rule as the worst-point
        // search.
        removeBorderVerticesInConstraints(bottomBorderVertices, bottomBorderHeights, localConstraintRings);
        removeBorderVerticesInConstraints(rightBorderVertices, rightBorderHeights, localConstraintRings);
        removeBorderVerticesInConstraints(topBorderVertices, topBorderHeights, localConstraintRings);
        removeBorderVerticesInConstraints(leftBorderVertices, leftBorderHeights, localConstraintRings);

        // The end vertices kept above inside a constraint area get its relative height.
        applyRelativeHeightToBorderVerticesInConstraints(bottomBorderVertices, bottomBorderHeights, localConstraintRings,
                                                         constraintGroupRings, constraintGroupBounds, constraintGroupRelativeHeights);
        applyRelativeHeightToBorderVerticesInConstraints(rightBorderVertices, rightBorderHeights, localConstraintRings,
                                                         constraintGroupRings, constraintGroupBounds, constraintGroupRelativeHeights);
        applyRelativeHeightToBorderVerticesInConstraints(topBorderVertices, topBorderHeights, localConstraintRings,
                                                         constraintGroupRings, constraintGroupBounds, constraintGroupRelativeHeights);
        applyRelativeHeightToBorderVerticesInConstraints(leftBorderVertices, leftBorderHeights, localConstraintRings,
                                                         constraintGroupRings, constraintGroupBounds, constraintGroupRelativeHeights);

        // Create Delaunay constraints for borders
        std::vector<CDT::V2d<float> > borderVertices;
        borderVertices.insert(borderVertices.end(), bottomBorderVertices.begin(), bottomBorderVertices.end());
        borderVertices.insert(borderVertices.end(), rightBorderVertices.begin(), rightBorderVertices.end());
        borderVertices.insert(borderVertices.end(), topBorderVertices.begin(), topBorderVertices.end());
        borderVertices.insert(borderVertices.end(), leftBorderVertices.begin(), leftBorderVertices.end());
        std::vector<float> borderHeights;
        borderHeights.insert(borderHeights.end(), bottomBorderHeights.begin(), bottomBorderHeights.end());
        borderHeights.insert(borderHeights.end(), rightBorderHeights.begin(), rightBorderHeights.end());
        borderHeights.insert(borderHeights.end(), topBorderHeights.begin(), topBorderHeights.end());
        borderHeights.insert(borderHeights.end(), leftBorderHeights.begin(), leftBorderHeights.end());

        // Crossings come straight from the clipping step, so they are inserted into the border
        // loop directly rather than rediscovered through local-space segment intersection.
        applyTerrainHeightToBorderCrossings(constraintBorderCrossings, constraintBorderCrossingsFollowTerrain,
                                            constraintBorderCrossingsRelativeHeight,
                                            terrainBorderVertices, terrainBorderHeights,
                                            constraintVertices, constraintHeights);
        insertConstraintBorderCrossings(borderVertices, borderHeights, constraintBorderCrossings);

        for (CDT::VertInd i = constraintVertices.size(); i < constraintVertices.size() + borderVertices.size() - 1; ++i) {
            constraintEdges.push_back(CDT::Edge(i, i + 1));
        }
        constraintEdges.push_back(CDT::Edge(constraintVertices.size() + borderVertices.size() - 1, constraintVertices.size()));
        constraintVertices.insert(constraintVertices.end(), borderVertices.begin(), borderVertices.end());

        //addDebugTime("constraints", startTime);
        //startTime = osg::Timer::instance()->tick();

        // Separate border heights, since CDT is 2D
        constraintHeights.insert(constraintHeights.end(), borderHeights.begin(), borderHeights.end());

        // Sanitize the complete graph, including the tile border. Clipped shape constraints
        // commonly end in the interior of a border edge and must share that endpoint before
        // CDT receives it.
        mergeDuplicateConstraintVertices(constraintVertices, constraintEdges, constraintHeights);
        removeCoveredConstraintEdges(constraintVertices, constraintEdges);
        splitIntersectingConstraintEdges(constraintVertices, constraintEdges, constraintHeights);
        separateTouchingConstraintVertices(constraintVertices, constraintEdges);

        //addDebugTime("border heights", startTime);
        //startTime = osg::Timer::instance()->tick();

        triangulatedVertices = new osg::Vec3Array();

        // Delaunay-triangulate tile with only borders and center point first, and add points until max error is fulfilled
        // Just in case, set a maximum number of loops
        std::vector<CDT::V2d<float> > cdtVertices; // 2D vertices excl. borders
        std::vector<float> cdtHeights; // Heights excl. borders
        unsigned int loopNumber = 1;
        unsigned int maxNumLoops = 100000;
        unsigned int lastNumVertices = 0;
        double lastError = -999.0;
        unsigned int numEqual = 0;

        //addDebugTime("prepare delaunay", startTime);
        //startTime = osg::Timer::instance()->tick();

        // Prepare height field bbox (loop invariant). Built from the double-precision _extents,
        // exactly like the mesh vertices above, rather than from the float grid origin: for large
        // projected coordinates the float origin is off by up to half a float ulp (tenths of a
        // meter), which shifted the samples relative to the triangulation.
        osg::Vec3d heightFieldMin(_extents.xMin(), _extents.yMin(), 0.0);
        osg::Vec3d heightFieldMax(_extents.xMax(), _extents.yMax(), 0.0);
        osg::BoundingBox heightFieldBbox{osg::Vec3(heightFieldMin), osg::Vec3(heightFieldMax)};
        if (useLocalToTileTransform) {
            heightFieldBbox._min = computeLocalPosition(_worldToLocal, heightFieldMin);
            heightFieldBbox._max = computeLocalPosition(_worldToLocal, heightFieldMax);
        }

        //addDebugTime("height field bbox", startTime);

        // Kept alive across iterations so the mesh only has to be translated to OSG once, after
        // the loop has converged on the final triangulation.
        CDT::Triangulation<float> delaunayTriangulation;

        ConstraintSampleMask constraintMask(grid.get(), heightFieldBbox, localConstraintRings);

        while (maximumError > 0.0 && currentError > maximumError && loopNumber < maxNumLoops) {
            //osg::Timer_t loopstartTime = osg::Timer::instance()->tick();
            //startTime = osg::Timer::instance()->tick();

            // Now Delaunay-triangulate
            delaunaySucceeded = true;
            delaunayTriangulation = CDT::Triangulation<float>();
            try {
                delaunayTriangulation.insertVertices(constraintVertices);
                delaunayTriangulation.insertVertices(cdtVertices);
                delaunayTriangulation.insertEdges(constraintEdges);
                delaunayTriangulation.eraseSuperTriangle();
            }
            catch (const CDT::IntersectingConstraintsError &ex) {
                const CDT::Edge &e1 = ex.e1();
                const CDT::Edge &e2 = ex.e2();
                osg::Vec3d e1v1 = computeGlobalConstraintPosition(constraintVertices, constraintHeights, e1.v1(), et, mapLatLongsToXYZ, useLocalToTileTransform, _localToWorld);
                osg::Vec3d e1v2 = computeGlobalConstraintPosition(constraintVertices, constraintHeights, e1.v2(), et, mapLatLongsToXYZ, useLocalToTileTransform, _localToWorld);
                osg::Vec3d e2v1 = computeGlobalConstraintPosition(constraintVertices, constraintHeights, e2.v1(), et, mapLatLongsToXYZ, useLocalToTileTransform, _localToWorld);
                osg::Vec3d e2v2 = computeGlobalConstraintPosition(constraintVertices, constraintHeights, e2.v2(), et, mapLatLongsToXYZ, useLocalToTileTransform, _localToWorld);

                log(osg::WARN, "ERROR: Delaunay triangulation failed: %s", ex.what());
                log(osg::WARN, "       intersecting constraint edges at (%.9f %.9f %.9f - %.9f %.9f %.9f) and (%.9f %.9f %.9f - %.9f %.9f %.9f)",
                    e1v1.x(), e1v1.y(), e1v1.z(), e1v2.x(), e1v2.y(), e1v2.z(),
                    e2v1.x(), e2v1.y(), e2v1.z(), e2v2.x(), e2v2.y(), e2v2.z());

                delaunaySucceeded = false;
                break;
            }
            catch (std::exception &ex) {
                log(osg::WARN, "ERROR: Delaunay triangulation failed: %s", ex.what());

                // TEMP
                /*
                std::ofstream objStream("C:\\tmp\\test.obj");
                for (std::vector<CDT::V2d<float> >::iterator it2 = constraintVertices.begin(); it2 != constraintVertices.end(); ++it2)
                    objStream << "v " << it2->x << " " << it2->y << " 0" << std::endl;
                objStream << std::endl;
                for (CDT::EdgeVec::iterator it2 = constraintEdges.begin(); it2 != constraintEdges.end(); ++it2)
                    objStream << "l " << (it2->v1() + 1) << " " << (it2->v2() + 1) << std::endl;
                objStream.close();
                */

                delaunaySucceeded = false;
                break;
            }
            catch (std::string ex) {
                log(osg::WARN, "ERROR: Delaunay triangulation failed: %s", ex);
                delaunaySucceeded = false;
                break;
            }
            catch (...) {
                log(osg::WARN, "ERROR: Delaunay triangulation failed");
                delaunaySucceeded = false;
                break;
            }

            //addDebugTime("delaunay", startTime);
            //startTime = osg::Timer::instance()->tick();

            // See if we got any triangles
            if (delaunayTriangulation.triangles.empty()) {
                log(osg::WARN, "ERROR: Delaunay triangulation empty");
                delaunaySucceeded = false;
                break;
            }

            //addDebugTime("check empty", startTime);

            // Number of vertices this triangulation was built from, used by the infinite-loop
            // guard below (the new batch is appended to cdtVertices further down).
            unsigned int numLoopVertices = (unsigned int)(constraintVertices.size() + cdtVertices.size());

            //startTime = osg::Timer::instance()->tick();

            // Find batchSize most differing points
            WorstPointsFinder worstPointFinder(delaunayTriangulation, constraintHeights, cdtHeights, grid, heightFieldBbox, maximumError, batchSize, batchMaxDist2, constraintMask);

            //addDebugTime("WorstPointsFinder constructor", startTime);

            // (separate time measurement within getWorstPointPerError)
            //startTime = osg::Timer::instance()->tick();
            std::map<float, osg::Vec3> worstPointsPerError = worstPointFinder.getWorstPointPerError();
            //addDebugTime("getWorstPointPerError total", startTime);

            if (!worstPointsPerError.empty()) {
                //startTime = osg::Timer::instance()->tick();

                for (std::map<float, osg::Vec3>::iterator it = worstPointsPerError.begin(); it != worstPointsPerError.end(); ++it) {
                    cdtVertices.push_back(CDT::V2d<float>(it->second.x(), it->second.y()));
                    cdtHeights.push_back(it->second.z());
                }

                currentError = worstPointsPerError.rbegin()->first;

                //addDebugTime("add new vertices and heights", startTime);
                //startTime = osg::Timer::instance()->tick();

                // Pragmatic avoidance of infinite loop
                // (seems to be a bug in DelaunayTriangulator causing t-vertices with cracks somehow,
                //  resulting in the addition of the same point over and over again)
                if (currentError == lastError && numLoopVertices == lastNumVertices) {
                    ++numEqual;
                    if (numEqual > 10) {
                        // Bail out after 10 equal results
                        log(osg::WARN, "WARNING: Give up after repeated error %f and %d triangles", currentError, numLoopVertices);
                        break;
                    }
                }
                else {
                    numEqual = 0;
                }
                lastError = currentError;
                lastNumVertices = numLoopVertices;

                //addDebugTime("pragmatic avoidance of infinite loop", startTime);
            }
            else {
                break;
            }
            //addDebugTime("delaunay loop total", loopStartTime);
            ++loopNumber;
        }
        if (delaunaySucceeded) {
            log(osg::NOTICE, "Level %d tile %d,%d: %d incremental Delaunay loops", _level, _tileX, _tileY, loopNumber);

            //startTime = osg::Timer::instance()->tick();

            // Translate the converged triangulation to OSG. Only the final mesh is needed, so
            // this runs once instead of on every incremental loop. The vertices are taken from
            // the triangulation itself, so any batch added after the last triangulation is left
            // out (the triangle indices would not reference it).
            triangulatedVertices->erase(triangulatedVertices->begin(), triangulatedVertices->end());
            triangulatedVertices->reserve(delaunayTriangulation.vertices.size());
            for (size_t i = 0; i < delaunayTriangulation.vertices.size(); ++i) {
                const CDT::V2d<float> &vtx = delaunayTriangulation.vertices[i];
                float h = i >= constraintHeights.size() ? cdtHeights[i - constraintHeights.size()] : constraintHeights[i];
                triangulatedVertices->push_back(osg::Vec3(vtx.x, vtx.y, h));
            }
            geometry->setVertexArray(triangulatedVertices);
            // Classify each triangle by its centroid: triangles whose centroid falls inside a
            // shape-file constraint area go into constraintTriangleIndices, the rest into
            // terrainTriangleIndices. The full mesh (both lists) is drawn as a single primitive
            // set for now so the smoothing/tex-coord/curtain passes below see every triangle; the
            // constraint triangles are split off into their own Geode once the mesh is finalized.
            terrainTriangleIndices.clear();
            constraintTriangleIndices.clear();
            for (size_t g = 0; g < constraintGroupTriangles.size(); ++g)
                constraintGroupTriangles[g].clear();
            //osg::Timer_t classifyTrianglesStartTime = osg::Timer::instance()->tick();
            for (CDT::TriangleVec::iterator it = delaunayTriangulation.triangles.begin(); it != delaunayTriangulation.triangles.end(); ++it) {
                GLuint i0 = it->vertices[0];
                GLuint i1 = it->vertices[1];
                GLuint i2 = it->vertices[2];

                const osg::Vec3& p0 = (*triangulatedVertices)[i0];
                const osg::Vec3& p1 = (*triangulatedVertices)[i1];
                const osg::Vec3& p2 = (*triangulatedVertices)[i2];
                float cx = (p0.x() + p1.x() + p2.x()) / 3.0f;
                float cy = (p0.y() + p1.y() + p2.y()) / 3.0f;

                int group = constraintGroupForPoint(cx, cy, constraintGroupRings, constraintGroupBounds);
                if (group >= 0) {
                    constraintGroupTriangles[group].push_back(i0);
                    constraintGroupTriangles[group].push_back(i1);
                    constraintGroupTriangles[group].push_back(i2);
                    constraintTriangleIndices.push_back(i0);
                    constraintTriangleIndices.push_back(i1);
                    constraintTriangleIndices.push_back(i2);
                }
                else {
                    terrainTriangleIndices.push_back(i0);
                    terrainTriangleIndices.push_back(i1);
                    terrainTriangleIndices.push_back(i2);
                }
            }
            //addDebugTime("translate to OSG: classify triangles", classifyTrianglesStartTime);
            std::vector<GLuint> indices(terrainTriangleIndices);
            indices.insert(indices.end(), constraintTriangleIndices.begin(), constraintTriangleIndices.end());
            if (indices.empty())
                delaunaySucceeded = false;
            else
                geometry->addPrimitiveSet(new osg::DrawElementsUInt(GL_TRIANGLES, indices.size(), &(indices.front())));

            //addDebugTime("translate to OSG", startTime);
        }
    }

    if (!delaunaySucceeded) {
        // Failed or skipped delaunay, fallback to regular mesh
        if (maximumError > 0.0)
            std::cerr << std::endl << "WARNING: Failed performing Delaunay triangulation, gave up at error " << currentError << " / max " << maximumError << ". Fallback to regular mesh!" << std::endl << std::endl;

        // Drop any primitive set left over from an aborted Delaunay loop, it indexes the discarded vertex array
        unsigned int numPrims = geometry->getNumPrimitiveSets();
        if (numPrims > 0)
            geometry->removePrimitiveSet(0, numPrims);
        // Fallback grid triangles are all kept as regular terrain in a single node: the
        // constraint classification below is disabled on purpose.
        terrainTriangleIndices.clear();
        constraintTriangleIndices.clear();
        for (size_t g = 0; g < constraintGroupTriangles.size(); ++g)
            constraintGroupTriangles[g].clear();
        pointsToProtectDuringSimplification.clear();

        // This mesh gets simplified below (same condition), so reuse the Ramer-Douglas-Peucker
        // reduced borders computed for the Delaunay path rather than the full border rows/columns.
        bool reducedBorders = false;
        if (!regular && _dataSet->getSimplifyTerrain() && maximumError > 0.0 &&
            !(simplifiedBottomColumns.empty() && simplifiedRightRows.empty() &&
              simplifiedTopRows.empty() && simplifiedLeftRows.empty()))
        {
            osg::ref_ptr<osg::Vec3Array> reducedBorderVertices = new osg::Vec3Array;
            reducedBorders = buildReducedBorderGrid(
                *origVertices, numColumns, numRows,
                simplifiedBottomColumns, simplifiedRightRows, simplifiedTopRows, simplifiedLeftRows,
                *reducedBorderVertices, terrainTriangleIndices, pointsToProtectDuringSimplification
            );
            if (reducedBorders) {
                triangulatedVertices = reducedBorderVertices;
            }
            else {
                terrainTriangleIndices.clear();
                pointsToProtectDuringSimplification.clear();
            }
        }

        if (!reducedBorders) {
            triangulatedVertices = origVertices;
            terrainTriangleIndices.reserve(2*3*(numColumns-1)*(numRows-1));
            for(r=0;r<numRows-1;++r)
            {
                for(c=0;c<numColumns-1;++c)
                {
                    unsigned int i00 = (r)*numColumns+c;
                    unsigned int i10 = (r)*numColumns+c+1;
                    unsigned int i01 = (r+1)*numColumns+c;
                    unsigned int i11 = (r+1)*numColumns+c+1;

                    float diff_00_11 = fabsf((*triangulatedVertices)[i00].z()-(*triangulatedVertices)[i11].z());
                    float diff_01_10 = fabsf((*triangulatedVertices)[i01].z()-(*triangulatedVertices)[i10].z());

                    unsigned int triangles[2][3];
                    if (diff_00_11<diff_01_10)
                    {
                        // diagonal between 00 and 11
                        triangles[0][0] = i00; triangles[0][1] = i10; triangles[0][2] = i11;
                        triangles[1][0] = i00; triangles[1][1] = i11; triangles[1][2] = i01;
                    }
                    else
                    {
                        // diagonal between 01 and 10
                        triangles[0][0] = i01; triangles[0][1] = i00; triangles[0][2] = i10;
                        triangles[1][0] = i01; triangles[1][1] = i10; triangles[1][2] = i11;
                    }

                    for (int ti = 0; ti < 2; ++ti)
                    {
                        //const osg::Vec3& p0 = (*triangulatedVertices)[triangles[ti][0]];
                        //const osg::Vec3& p1 = (*triangulatedVertices)[triangles[ti][1]];
                        //const osg::Vec3& p2 = (*triangulatedVertices)[triangles[ti][2]];
                        //float cx = (p0.x() + p1.x() + p2.x()) / 3.0f;
                        //float cy = (p0.y() + p1.y() + p2.y()) / 3.0f;

                        //int group = constraintGroupForPoint(cx, cy, constraintGroupRings, constraintGroupBounds);
                        //if (group >= 0) {
                        //    constraintGroupTriangles[group].push_back(triangles[ti][0]);
                        //    constraintGroupTriangles[group].push_back(triangles[ti][1]);
                        //    constraintGroupTriangles[group].push_back(triangles[ti][2]);
                        //    constraintTriangleIndices.push_back(triangles[ti][0]);
                        //    constraintTriangleIndices.push_back(triangles[ti][1]);
                        //    constraintTriangleIndices.push_back(triangles[ti][2]);
                        //}
                        //else {
                            terrainTriangleIndices.push_back(triangles[ti][0]);
                            terrainTriangleIndices.push_back(triangles[ti][1]);
                            terrainTriangleIndices.push_back(triangles[ti][2]);
                        //}
                    }
                }
            }

            // No reduced borders available, so the whole border has to stay put.
            for (c = 0; c < numColumns; ++c) {
                pointsToProtectDuringSimplification.push_back(c);
                pointsToProtectDuringSimplification.push_back((numRows - 1) * numColumns + c);
            }
            for (r = 1; r < numRows - 1; ++r) {
                pointsToProtectDuringSimplification.push_back(r * numColumns);
                pointsToProtectDuringSimplification.push_back(r * numColumns + numColumns - 1);
            }
        }

        geometry->setVertexArray(triangulatedVertices);
        std::vector<GLuint> gridIndices(terrainTriangleIndices);
        gridIndices.insert(gridIndices.end(), constraintTriangleIndices.begin(), constraintTriangleIndices.end());
        if (!gridIndices.empty())
            geometry->addPrimitiveSet(new osg::DrawElementsUInt(GL_TRIANGLES, gridIndices.size(), &(gridIndices.front())));
    }

    //startTime = osg::Timer::instance()->tick();

    // Smooth-shade (will create discontinous tile border normals)
    osgUtil::SmoothingVisitor sv;
    sv.smooth(*geometry);

    //addDebugTime("smooth", startTime);
    //startTime = osg::Timer::instance()->tick();

    // Map texture and apply tile border normals computed through equalization
    osg::ref_ptr<osg::Vec2Array> t = new osg::Vec2Array();
    geometry->setTexCoordArray(0, t);
    osg::ref_ptr<osg::Vec3Array> n = dynamic_cast<osg::Vec3Array*>(geometry->getNormalArray());
    osg::BoundingBox bbox = geometry->getBoundingBox();
    float bboxWidth = bbox.xMax() - bbox.xMin();
    float bboxHeight = bbox.yMax() - bbox.yMin();
    unsigned int i = 0;
    unsigned int j = 0;
    unsigned int heightDeltaIndex = 0;
    for (vi = 0; vi < triangulatedVertices->size(); ++vi) {
        osg::Vec3 pos = (*triangulatedVertices)[vi];
        t->push_back(osg::Vec2((pos.x() - bbox.xMin()) / bboxWidth, (pos.y() - bbox.yMin()) / bboxHeight));
        unsigned int position = NUMBER_OF_POSITIONS;
        if (pos.x() == bbox.xMin()) {
            i = 0;
            if (pos.y() == bbox.yMin()) {
                position = LEFT_BELOW;
                j = 0;
                heightDeltaIndex = 0;
            }
            else if (pos.y() == bbox.yMax()) {
                position = ABOVE_LEFT;
                j = numRows - 1;
                heightDeltaIndex = 0;
            }
            else {
                position = LEFT;
                j = (pos.y() - (bbox.yMin() + delta_Y)) / delta_Y;
                heightDeltaIndex = j;
            }
        }
        else if (pos.x() == bbox.xMax()) {
            i = numColumns - 1;
            if (pos.y() == bbox.yMin()) {
                position = BELOW_RIGHT;
                j = 0;
                heightDeltaIndex = 0;
            }
            else if (pos.y() == bbox.yMax()) {
                position = RIGHT_ABOVE;
                j = numRows - 1;
                heightDeltaIndex = 0;
            }
            else {
                position = RIGHT;
                j = (pos.y() - (bbox.yMin() + delta_Y)) / delta_Y;
                heightDeltaIndex = j;
            }
        }
        else if (pos.y() == bbox.yMin()) {
            position = BELOW;
            i = (pos.x() - (bbox.xMin() + delta_X)) / delta_X;
            j = 0;
            heightDeltaIndex = i;
        }
        else if (pos.y() == bbox.yMax()) {
            position = ABOVE;
            i = (pos.x() - (bbox.xMin() + delta_X)) / delta_X;
            j = numRows - 1;
            heightDeltaIndex = i;
        }
        else {
            continue;
        }

        if (_heightDeltas[position].empty())
            continue;

        if (heightDeltaIndex >= _heightDeltas[position].size()) {
            std::cerr << "ERROR: Invalid height delta index " << heightDeltaIndex << " for position " << position << std::endl;
            continue;
        }

        osg::Vec3& normal = (*n)[vi];
        osg::Vec2 heightDelta = _heightDeltas[position][heightDeltaIndex];

        if (mapLatLongsToXYZ)
        {
            double X = orig_X + delta_X*(double)i;
            double Y = orig_Y + delta_Y*(double)j;
            double Z = orig_Z + grid->getHeight(i,j);
            if (std::isnan(Z))
                Z = 0.0;

            osg::Matrixd normalLocalToWorld;
            et->computeLocalToWorldTransformFromLatLongHeight(osg::DegreesToRadians(Y),osg::DegreesToRadians(X),Z,normalLocalToWorld);
            osg::Matrixd normalToLocalReferenceFrame(normalLocalToWorld*_worldToLocal);

            // need to compute the x and y delta for this point in space.
            double X0, Y0, Z0;
            double X1, Y1, Z1;
            double X2, Y2, Z2;

            et->convertLatLongHeightToXYZ(osg::DegreesToRadians(Y),osg::DegreesToRadians(X),Z,
                                            X0,Y0,Z0);

            et->convertLatLongHeightToXYZ(osg::DegreesToRadians(Y),osg::DegreesToRadians(X+delta_X),Z,
                                            X1,Y1,Z1);

            et->convertLatLongHeightToXYZ(osg::DegreesToRadians(Y+delta_Y),osg::DegreesToRadians(X),Z,
                                            X2,Y2,Z2);
                                               
            X1 -= X0;
            Y1 -= Y0;
            Z1 -= Z0;
                                               
            X2 -= X0;
            Y2 -= Y0;
            Z2 -= Z0;

            float xInterval = sqrt(X1*X1 + Y1*Y1 + Z1*Z1);
            float yInterval = sqrt(X2*X2 + Y2*Y2 + Z2*Z2);

            // need to set up the normal from the scaled heightDelta.
            normal.x() = -heightDelta.x() / xInterval;
            normal.y() = -heightDelta.y() / yInterval;
            normal.z() = 1.0f;

            normal = osg::Matrixd::transform3x3(normal,normalToLocalReferenceFrame);
            normal.normalize();
                    
        }
        else
        {
            normal.x() = -heightDelta.x() / grid->getXInterval();
            normal.y() = -heightDelta.y() / grid->getYInterval();
            normal.z() = 1.0f;
            normal.normalize();
        }
    }

    //addDebugTime("map texture", startTime);

    if (useClusterCullingCallback)
    {
        //startTime = osg::Timer::instance()->tick();

        // set up cluster cullling
        osg::ClusterCullingCallback* ccc = new osg::ClusterCullingCallback;

        ccc->set(center_position + transformed_center_normal*max_cluster_culling_height ,
                 transformed_center_normal,
                 min_dot_product,
                 max_cluster_culling_radius);
        geometry->setCullCallback(ccc);

        //addDebugTime("setup cluster culling", startTime);
    }
    
    //startTime = osg::Timer::instance()->tick();

    osg::Geode* geode = new osg::Geode;
    geode->addDrawable(geometry);

    //addDebugTime("create geode", startTime);
    //startTime = osg::Timer::instance()->tick();

    // Kept so the mesh triangle set can be told apart from the curtain skirt set added below.
    osg::ref_ptr<osg::PrimitiveSet> meshPrimitiveSet =
        geometry->getNumPrimitiveSets() > 0 ? geometry->getPrimitiveSet(0) : NULL;

    // Simplify if Delaunay failed and not deliberately regular
    if (!delaunaySucceeded && !regular && _dataSet->getSimplifyTerrain() && maximumError > 0.0) {
        log(osg::NOTICE, "Simplify fallback regular mesh to error level (will take time)...");

        // Set low sample ratio to let maximum error rule (we have already adjusted mesh density)
        osgUtil::Simplifier simplifier(0.000001, maximumError / 2.0);
        simplifier.setDoTriStrip(false);
        simplifier.setSmoothing(false);
        simplifier.simplify(*geometry, pointsToProtectDuringSimplification);  // this will replace the normal vector with a new one

        log(osg::NOTICE, "simplification done.");
    }

    // Create curtains, skipping the triangles that belong to a constraint area
    CreateCurtainsVisitor createCurtainsVisitor(geometry->getBoundingBox(), skirtLength, constraintTriangleIndices);
    geometry->accept(createCurtainsVisitor);

    //addDebugTime("create curtains", startTime);

    // Move the constraint-interior triangles into their own Geodes so they remain distinct,
    // easily-locatable groups after the tile is exported to the .osg family of formats. One Geode
    // is created per constraint shape file, named after the shape file's simple file name. Each
    // constraint geometry shares the finalized vertex/normal/tex-coord arrays and state set with
    // the terrain geometry, so shading matches exactly along the constraint boundary and no
    // vertices are duplicated. The terrain geometry keeps only the non-constraint triangles (plus
    // its curtain skirt); the constraint triangles are removed from it to avoid double drawing.
    std::vector<osg::ref_ptr<osg::Geode> > constraintGeodes;
    if (!constraintTriangleIndices.empty())
    {
        // Drop the combined terrain+constraint triangle set from the terrain geometry, leaving
        // the curtain skirt in place, then re-add the non-constraint triangles only.
        for (unsigned int pi = 0; pi < geometry->getNumPrimitiveSets(); ++pi)
        {
            if (geometry->getPrimitiveSet(pi) == meshPrimitiveSet.get())
            {
                geometry->removePrimitiveSet(pi);
                break;
            }
        }
        if (!terrainTriangleIndices.empty())
            geometry->addPrimitiveSet(new osg::DrawElementsUInt(GL_TRIANGLES, terrainTriangleIndices.size(), &(terrainTriangleIndices.front())));

        for (size_t g = 0; g < constraintGroupTriangles.size(); ++g)
        {
            std::vector<GLuint>& groupTriangles = constraintGroupTriangles[g];
            if (groupTriangles.empty())
                continue;

            osg::Geometry* constraintGeometry = new osg::Geometry;
            constraintGeometry->setVertexArray(geometry->getVertexArray());
            if (geometry->getNormalArray())
                constraintGeometry->setNormalArray(geometry->getNormalArray(), geometry->getNormalArray()->getBinding());
            if (geometry->getTexCoordArray(0))
                constraintGeometry->setTexCoordArray(0, geometry->getTexCoordArray(0));
            constraintGeometry->setStateSet(geometry->getStateSet());
            constraintGeometry->addPrimitiveSet(new osg::DrawElementsUInt(GL_TRIANGLES, groupTriangles.size(), &(groupTriangles.front())));
            constraintGeometry->setName(constraintGroupNames[g]);
            constraintGeometry->setUserValue("ConstraintTriangles", true);

            osg::Geode* constraintGeode = new osg::Geode;
            constraintGeode->setName(constraintGroupNames[g]);
            constraintGeode->setUserValue("ConstraintTriangles", true);
            constraintGeode->addDrawable(constraintGeometry);
            constraintGeodes.push_back(constraintGeode);
        }
    }

    if (useLocalToTileTransform)
    {
        //startTime = osg::Timer::instance()->tick();

        osg::MatrixTransform* mt = new osg::MatrixTransform;
        mt->setMatrix(_localToWorld);
        mt->addChild(geode);
        for (size_t ci = 0; ci < constraintGeodes.size(); ++ci)
            mt->addChild(constraintGeodes[ci]);
        
        bool addLocalAxes = false;
        if (addLocalAxes)
        {
            float s = geode->getBound().radius()*0.5f;
            osg::MatrixTransform* scaleAxis = new osg::MatrixTransform;
            scaleAxis->setMatrix(osg::Matrix::scale(s,s,s));
            scaleAxis->addChild(osgDB::readNodeFile("axes.osg"));
            mt->addChild(scaleAxis);
        }

        //addDebugTime("create local to tile transform", startTime);
                
        if (!delaunaySucceeded)
          mt->setName("regular");
        return mt;
    }
    else
    {
        if (!constraintGeodes.empty())
        {
            osg::Group* group = new osg::Group;
            group->addChild(geode);
            for (size_t ci = 0; ci < constraintGeodes.size(); ++ci)
                group->addChild(constraintGeodes[ci]);
            if (!delaunaySucceeded)
              group->setName("regular");
            return group;
        }
        if (!delaunaySucceeded)
          geode->setName("regular");
        return geode;
    }
}

void DestinationTile::readFrom(Source* source)
{
    bool optionalLayerSet = _dataSet->isOptionalLayerSet(source->getSetName());
    log(osg::NOTICE,"DestinationTile::readFrom(SetName=%s, FileName=%s)",source->getSetName().c_str(), source->getFileName().c_str());
    if (optionalLayerSet) log(osg::NOTICE,"  is an optional layer set");

    if (source && 
        source->intersects(*this) &&
        _level>=source->getMinLevel() && _level<=source->getMaxLevel() && 
        source->getSourceData())
    {
        log(osg::INFO,"DestinationTile::readFrom -> SourceData::read() ");
        log(osg::INFO,"    destination._level=%d\t%d\t%d",_level,source->getMinLevel(),source->getMaxLevel());

        SourceData* data = source->getSourceData();
        switch(source->getType())
        {
            case(Source::IMAGE):
            {
                unsigned int layerNum = source->getLayer();
                switch(_dataSet->getLayerInheritance())
                {
                    case(BuildOptions::INHERIT_LOWEST_AVAILABLE):
                    {
                        if (layerNum==0)
                        {
                            // copy the base layer 0 into layer 0 and all subsequent layers to provide a backdrop.
                            for(unsigned int i=0;i<getNumLayers();++i)
                            {
                                ImageSet& imageSet = getImageSet(i);
                                if (imageSet._layerSetImageDataMap.empty()) continue;

                                ImageData& imageData = imageSet._layerSetImageDataMap.begin()->second;
                                if (imageData._imageDestination.valid())
                                {
                                    data->read(*(imageData._imageDestination));
                                }
                            }
                        }
                        else
                        {
                            // copy specific layer.
                            ImageSet& imageSet = getImageSet(layerNum);
                            if (imageSet._layerSetImageDataMap.empty()) break;
                            
                            ImageData& imageData = imageSet._layerSetImageDataMap.begin()->second;
                            if (layerNum<getNumLayers() && imageData._imageDestination.valid())
                            {
                                data->read(*(imageData._imageDestination));
                            }
                        }
                        break;
                    }
                    case(BuildOptions::INHERIT_NEAREST_AVAILABLE):
                    {
                        // copy the current layer into this and all subsequent layers to provide a backdrop.
                        for(unsigned int i=layerNum;i<getNumLayers();++i)
                        {
                            ImageSet& imageSet = getImageSet(i);
                            if (imageSet._layerSetImageDataMap.empty()) continue;

                            ImageData& imageData = imageSet._layerSetImageDataMap.begin()->second;
                            if (imageData._imageDestination.valid())
                            {
                                data->read(*(imageData._imageDestination));
                            }
                        }
                        break;
                    }
                    case(BuildOptions::NO_INHERITANCE):
                    {
                        if (layerNum<getNumLayers())
                        {
                            ImageSet& imageSet = getImageSet(layerNum);
                            if (imageSet._layerSetImageDataMap.empty()) break;

                            ImageData& imageData = imageSet._layerSetImageDataMap.begin()->second;
                            if (imageData._imageDestination.valid())
                            {
                                data->read(*(imageData._imageDestination));
                            }
                        }
                        break;
                    }
                }
                break;
            }
            case(Source::HEIGHT_FIELD):
            {
                if (_terrain.valid()) data->read(*_terrain);
                break;
            }
            case(Source::MODEL):
            {
                if (!_models) _models = new DestinationData(_dataSet);
                data->read(*_models);
                break;
            }
            case(Source::SHAPEFILE):
            {
                if (!_models) _models = new DestinationData(_dataSet);
                data->read(*_models);
                break;
            }
            default:
            {
                log(osg::NOTICE,"DestinationTile::readFrom() source type of file %s not handled", source->getFileName().c_str());
                break;
            }
        }
    }
}

void DestinationTile::readFrom(CompositeSource* sourceGraph)
{
    if (sourceGraph)
    {

        allocate();

        unsigned int numChecked = 0;
        for(CompositeSource::source_iterator itr(sourceGraph);itr.valid();++itr)
        {
            ++numChecked;
            readFrom(itr->get());
        }
        
        log(osg::INFO,"DestinationTile::readFrom(CompositeSource* ) numChecked %i",numChecked);

        optimizeResolution();
    }
    else
    {
        readFrom();
    }
}


void DestinationTile::readFrom()
{
    allocate();

    log(osg::INFO,"DestinationTile::readFrom() %i",_sources.size());
    for(Sources::iterator itr = _sources.begin();
        itr != _sources.end();
        ++itr)
    {
        readFrom(itr->get());
    }

    optimizeResolution();

}



void DestinationTile::unrefData()
{
    _imageLayerSet.clear();
    _terrain = 0;
    _models = 0;
    
    _createdScene = 0;
    _stateset = 0;
}


osg::Vec2 DestinationTile::getSmoothHeightDelta(osg::HeightField *hf, const unsigned int &c, const unsigned int &r)
{
    // 7x7 medium height field delta calculation

    unsigned int numCols = hf->getNumColumns();
    unsigned int numRows = hf->getNumRows();

    std::vector<float> xvec, yvec;
    unsigned int fromCol = static_cast<unsigned int>(std::max<int>(c - 3, 0));
    unsigned int toCol = std::min<unsigned int>(c + 3, numCols - 1);
    unsigned int fromRow = static_cast<unsigned int>(std::max<int>(r - 3, 0));
    unsigned int toRow = std::min<unsigned int>(r + 3, numRows - 1);
    for (unsigned int j = fromRow; j <= toRow; ++j) {
        for (unsigned int i = fromCol; i <= toCol; ++i) {
            osg::Vec2 heightDelta = hf->getHeightDelta(i, j);
            xvec.push_back(heightDelta.x());
            yvec.push_back(heightDelta.y());
        }
    }

    std::sort(xvec.begin(), xvec.end());
    std::sort(yvec.begin(), yvec.end());

    if (xvec.size() % 2 == 0) {
        return osg::Vec2(
            0.5f * (xvec[xvec.size() / 2 - 1] + xvec[xvec.size() / 2]),
            0.5f * (yvec[yvec.size() / 2 - 1] + yvec[yvec.size() / 2])
        );
    }
    else {
        return osg::Vec2(
            xvec[xvec.size() / 2],
            yvec[yvec.size() / 2]
        );
    }
}


void DestinationTile::densifyBorderIndices(std::vector<unsigned int> &indices, const unsigned int &totalLength, const unsigned int &maxDiffFactor) {
    if (indices.empty())
      return;

    unsigned int maxDiff = totalLength / maxDiffFactor;
    if (maxDiff == 0)
      return;

    std::vector<unsigned int>::iterator it = indices.begin();
    unsigned int prevIndex = *it;
    ++it;
    while (it != indices.end()) {
        while (*it > prevIndex + maxDiff) {
            unsigned int middleIndex = (*it + prevIndex) / 2;
            it = indices.insert(it, middleIndex);
        }
        prevIndex = *it;
        ++it;
    }
}


void DestinationTile::addRequiredResolutions(CompositeSource* sourceGraph)
{
    for(CompositeSource::source_iterator itr(sourceGraph);itr.valid();++itr)
    {
        Source* source = itr->get();
        if (source && source->intersects(*this))
        {
            if (source->getType()==Source::IMAGE)
            {
                unsigned int numCols,numRows;
                double resX, resY;
                if (computeImageResolution(source->getLayer(),source->getSwitchSetName(), numCols,numRows,resX,resY))
                {
                    source->addRequiredResolution(resX,resY);
                }
            }

            if (source->getType()==Source::HEIGHT_FIELD)
            {
                unsigned int numCols,numRows;
                double resX, resY;
                if (computeTerrainResolution(numCols,numRows,resX,resY))
                {
                    source->addRequiredResolution(resX,resY);
                }
            }
        }

    }
}

void CompositeDestination::computeNeighboursFromQuadMap()
{
    // handle leaves
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        (*titr)->computeNeighboursFromQuadMap();
    }
    
    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->computeNeighboursFromQuadMap();
    }
}

void CompositeDestination::addRequiredResolutions(CompositeSource* sourceGraph)
{
    // handle leaves
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        (*titr)->addRequiredResolutions(sourceGraph);
    }
    
    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->addRequiredResolutions(sourceGraph);
    }
}

void CompositeDestination::readFrom(CompositeSource* sourceGraph)
{
    log(osg::INFO,"CompositeDestination::readFrom() ");

    // handle leaves
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        (*titr)->readFrom(sourceGraph);
    }
    
    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->readFrom(sourceGraph);
    }
}

void CompositeDestination::addSource(Source* source)
{
    // handle leaves
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        (*titr)->addSource(source);
    }
    
    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->addSource(source);
    }
}


void CompositeDestination::computeMaximumSourceResolution()
{
    // handle leaves
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        (*titr)->computeMaximumSourceResolution();
    }
    
    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->computeMaximumSourceResolution();
    }
}

void CompositeDestination::equalizeBoundaries()
{
    // handle leaves
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        (*titr)->equalizeBoundaries();
    }
    
    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->equalizeBoundaries();
    }
}

bool CompositeDestination::anyNonFlat()
{
    // handle leaves
    for (TileList::iterator titr = _tiles.begin();
      titr != _tiles.end();
      ++titr)
    {
      if (!(*titr)->_flat)
        return true;
    }

    // handle chilren
    for (ChildList::iterator citr = _children.begin();
      citr != _children.end();
      ++citr)
    {
      if ((*citr)->anyNonFlat())
        return true;
    }

    return false;
}

void CompositeDestination::setAllFlat()
{
  // handle leaves
  for (TileList::iterator titr = _tiles.begin();
    titr != _tiles.end();
    ++titr)
  {
    (*titr)->optimizeResolution(true);
  }

  // handle chilren
  for (ChildList::iterator citr = _children.begin();
    citr != _children.end();
    ++citr)
  {
    (*citr)->setAllFlat();
  }
}

class CollectClusterCullingCallbacks : public osg::NodeVisitor
{
public:


    struct Triple
    {
        Triple():
            _object(0),
            _callback(0) {}
    
        Triple(osg::NodePath nodePath, osg::Object* object, osg::ClusterCullingCallback* callback):
            _nodePath(nodePath),
            _object(object),
            _callback(callback) {}

        Triple(const Triple& t):
            _nodePath(t._nodePath),
            _object(t._object),
            _callback(t._callback) {}

        Triple& operator = (const Triple& t)
        {
            _nodePath = t._nodePath;
            _object = t._object;
            _callback = t._callback;
            return *this;
        }

        osg::NodePath                   _nodePath;
        osg::Object*                    _object;
        osg::ClusterCullingCallback*    _callback;
    };

    typedef std::vector<Triple> ClusterCullingCallbackList;

    CollectClusterCullingCallbacks():
        osg::NodeVisitor(osg::NodeVisitor::TRAVERSE_ALL_CHILDREN) {}

    virtual void apply(osg::Group& group)
    {
        osgTerrain::Terrain* terrain = dynamic_cast<osgTerrain::Terrain*>(&group);
        if (terrain)
        {
            osg::ClusterCullingCallback* callback = dynamic_cast<osg::ClusterCullingCallback*>(terrain->getCullCallback());
            if (callback)
            {
                _callbackList.push_back(Triple(getNodePath(),terrain,callback));
            }
            return;
        }
        
        osgTerrain::TerrainTile* terrainTile = dynamic_cast<osgTerrain::TerrainTile*>(&group);
        if (terrainTile)
        {
            osg::ClusterCullingCallback* callback = dynamic_cast<osg::ClusterCullingCallback*>(terrainTile->getCullCallback());
            if (callback)
            {
                _callbackList.push_back(Triple(getNodePath(),terrain,callback));
            }
            return;
        }
        else
        {
            osg::NodeVisitor::apply(group);
        }
    }

    virtual void apply(osg::Geode& geode)
    {
        for(unsigned int i=0; i<geode.getNumDrawables();++i)
        {
            osg::ClusterCullingCallback* callback = dynamic_cast<osg::ClusterCullingCallback*>(geode.getDrawable(i)->getCullCallback());
            if (callback)
            {
                _callbackList.push_back(Triple(getNodePath(),geode.getDrawable(i),callback));
            }
        }
    }
    
    ClusterCullingCallbackList _callbackList;
    
};

osg::Node* CompositeDestination::createScene()
{
    if (_children.empty() && _tiles.empty()) return 0;
    
    if (_children.empty() && _tiles.size()==1) return _tiles.front()->createScene();
    
    if (_tiles.empty() && _children.size()==1) return _children.front()->createScene();

    if (_type==GROUP)
    {
        osg::Group* group = new osg::Group;
        for(TileList::iterator titr=_tiles.begin();
            titr!=_tiles.end();
            ++titr)
        {
            osg::Node* node = (*titr)->createScene();
            if (node) group->addChild(node);
        }

        // handle chilren
        for(ChildList::iterator citr=_children.begin();
            citr!=_children.end();
            ++citr)
        {
            osg::Node* node = (*citr)->createScene();
            if (node) group->addChild(node);
        }
        return group;
    }


#if 1
    typedef std::vector<osg::Node*>  NodeList;

    // collect all the local tiles
    NodeList tileNodes;
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        osg::Node* node = (*titr)->createScene();
        if (node) tileNodes.push_back(node);
    }

    NodeList childNodes;
    ChildList::iterator citr;
    for(citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        osg::Node* node = (*citr)->createScene();
        if (node) childNodes.push_back(node);
    }


    float cutOffDistance = -FLT_MAX;
    for(citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        cutOffDistance = osg::maximum(cutOffDistance,(*citr)->_maxVisibleDistance);
    }


    osg::LOD* myLOD = new osg::LOD;
 
    float farDistance = _dataSet->getMaximumVisibleDistanceOfTopLevel();
    if (tileNodes.size()==1)
    {
        myLOD->addChild(tileNodes.front());
    }
    else if (tileNodes.size()>1)
    {
        osg::Group* group = new osg::Group;
        for(NodeList::iterator itr=tileNodes.begin();
            itr != tileNodes.end();
            ++itr)
        {
            group->addChild(*itr);
        }
        myLOD->addChild(group);
    }
    
    if (childNodes.size()==1)
    {
        myLOD->addChild(childNodes.front());
    }
    else if (childNodes.size()>1)
    {
        osg::Group* group = new osg::Group;
        for(NodeList::iterator itr=childNodes.begin();
            itr != childNodes.end();
            ++itr)
        {
            group->addChild(*itr);
        }
        myLOD->addChild(group);
    }


    // find cluster culling callbacks on drawables and move them to the myLOD level.
    {
        CollectClusterCullingCallbacks collect;
        myLOD->accept(collect);

        if (!collect._callbackList.empty())
        {
            if (collect._callbackList.size()==1)
            {
                CollectClusterCullingCallbacks::Triple& triple = collect._callbackList.front();
            
                osg::Matrixd matrix = osg::computeLocalToWorld(triple._nodePath);
                
                triple._callback->transform(matrix);
                
                log(osg::INFO,"cluster culling matrix %f\t%f\t%f\t%f",matrix(0,0),matrix(0,1),matrix(0,2),matrix(0,3));
                log(osg::INFO,"                       %f\t%f\t%f\t%f",matrix(1,0),matrix(1,1),matrix(1,2),matrix(1,3));
                log(osg::INFO,"                       %f\t%f\t%f\t%f",matrix(2,0),matrix(2,1),matrix(2,2),matrix(2,3));
                log(osg::INFO,"                       %f\t%f\t%f\t%f",matrix(3,0),matrix(3,1),matrix(3,2),matrix(3,3));

                // moving cluster culling callback myLOD node.
                myLOD->setCullCallback(triple._callback);
                
                // remove it from the drawable.
                
                osg::Drawable* drawable = dynamic_cast<osg::Drawable*>(triple._object);
                if (drawable) drawable->setCullCallback(0);

                osg::Node* node = dynamic_cast<osg::Node*>(triple._object);
                if (node) node->setCullCallback(0);
            }
        }
    }
        
    cutOffDistance = osg::maximum(cutOffDistance, (float)(myLOD->getBound().radius()*_dataSet->getRadiusToMaxVisibleDistanceRatio()));
    
    myLOD->setRange(0,cutOffDistance,farDistance);
    myLOD->setRange(1,0,cutOffDistance);
    
    if (myLOD->getNumChildren()>0)
        myLOD->setCenter(myLOD->getBound().center());
    
    return myLOD;
#else
    // must be either a LOD or a PagedLOD

    typedef std::vector<osg::Node*>  NodeList;
    typedef std::map<float,NodeList> RangeNodeListMap;
    RangeNodeListMap rangeNodeListMap;

    // insert local tiles into range map
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        osg::Node* node = (*titr)->createScene();
        
        if (node)
        {
            double maxVisibleDistance = osg::maximum(_maxVisibleDistance, node->getBound().radius()*_dataSet->getRadiusToMaxVisibleDistanceRatio());
            rangeNodeListMap[maxVisibleDistance].push_back(node);
        }
    }

    // handle chilren
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        osg::Node* node = (*citr)->createScene();
        if (node)
        {
            double maxVisibleDistance = osg::maximum((*citr)->_maxVisibleDistance, node->getBound().radius()*_dataSet->getRadiusToMaxVisibleDistanceRatio());
            rangeNodeListMap[maxVisibleDistance].push_back(node);
        }
    }

    osg::LOD* lod = new osg::LOD;
    
    float farDistance = _dataSet->getMaximumVisibleDistanceOfTopLevel();

    unsigned int childNum = 0;
    for(RangeNodeListMap::reverse_iterator rnitr=rangeNodeListMap.rbegin();
        rnitr!=rangeNodeListMap.rend();
        ++rnitr)
    {
        float maxVisibleDistance = rnitr->first;
        NodeList& nodeList = rnitr->second;
        
        if (childNum==0)
        {
            // by deafult make the first child have a very visible distance so its always seen
            maxVisibleDistance = farDistance;
        }
        else
        {
            // set the previous child's minimum visible distance range
           lod->setRange(childNum-1,maxVisibleDistance,lod->getMaxRange(childNum-1));
        }
        
        osg::Node* child = 0;
        if (nodeList.size()==1)
        {
            child = nodeList.front();
        }
        else if (nodeList.size()>1)
        {
            osg::Group* group = new osg::Group;
            for(NodeList::iterator itr=nodeList.begin();
                itr!=nodeList.end();
                ++itr)
            {
                group->addChild(*itr);
            }
            child = group;
        }
    
        if (child)
        {
            
            lod->addChild(child,0,maxVisibleDistance);
            
            ++childNum;
        }
    }
    return lod;
#endif
}

bool CompositeDestination::areSubTilesComplete()
{
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        for(TileList::iterator itr=(*citr)->_tiles.begin();
            itr!=(*citr)->_tiles.end();
            ++itr)
        {
            if (!(*itr)->getTileComplete())
            {
                return false;
            }
        }
    }
    return true;
}

std::string CompositeDestination::getSubTileName()
{
    std::string filename = _name+"_subtile"+_dataSet->getDestinationTileExtension();
    log(osg::INFO,"CompositeDestination::getSubTileName()=%s",filename.c_str());
    return filename;
}


std::string CompositeDestination::getExternalSubTileName()
{
    std::string filename;
    
    bool externalFile = _dataSet->getOutputTaskDirectories();
    bool isLeaf = (_level == (_dataSet->getMaximumNumOfLevels()-1));
    bool isRoot = (_level == 0);

    if (externalFile && isRoot)
    {
        filename = _dataSet->getTaskName(_level,_tileX,_tileY) + std::string("/") + _name+"_subtile"+_dataSet->getDestinationTileExtension();
        log(osg::INFO,"CompositeDestination::getExternalSubTileName()=%s ROOT!!",filename.c_str());
    }
    else if (externalFile && isLeaf)
    {
        filename = std::string("../") + _dataSet->getTaskName(_level,_tileX,_tileY) + std::string("/") + _name+"_subtile"+_dataSet->getDestinationTileExtension();
        log(osg::INFO,"CompositeDestination::getExternalSubTileName()=%s LEAF!!",filename.c_str());
    }
    else
    {
        filename = _name+"_subtile"+_dataSet->getDestinationTileExtension();
        log(osg::INFO,"CompositeDestination::getExternalSubTileName()=%s",filename.c_str());
    }
    
    return filename;
}


std::string CompositeDestination::getTileFileName()
{
    if (_parent)
    {
        return getTilePath() + _parent->getSubTileName();
    }
    else
    {
        return getTilePath() + _dataSet->getDestinationTileBaseName() + _dataSet->getDestinationTileExtension();
    }
}

std::string CompositeDestination::getTilePath()
{
    if (_parent)
    {
        return _dataSet->getTaskOutputDirectory();
    }
    else
    {
        if (_level==0)
        {
            return _dataSet->getDirectory();
        }
        else
        {
            return _dataSet->getTaskOutputDirectory();
        }
    }
}

std::string CompositeDestination::getRelativePathForExternalSet(const std::string& setname)
{
    // first compute path to root
    std::string tilePath = getTilePath();
    std::string root = _dataSet->getDirectory();
    std::string::size_type pos = tilePath.find(root);
    if (pos==std::string::npos)
    {
        _dataSet->log(osg::NOTICE,"Error: CompositeDestination::getRelativePathForExternalSet() error in paths, root = %s, getTilePath()=%s",root.c_str(),tilePath.c_str());
        return setname + std::string("/");
    }
    
    if (pos!=0)
    {
        _dataSet->log(osg::NOTICE,"Error: CompositeDestination::getRelativePathForExternalSet() error in paths, root = %s, getTilePath()=%s",root.c_str(),tilePath.c_str());
        return setname + std::string("/");
    }
    
    _dataSet->log(osg::NOTICE,"CompositeDestination::getRelativePathForExternalSet() root = %s",root.c_str());
    _dataSet->log(osg::NOTICE,"CompositeDestination::getRelativePathForExternalSet() tilePath = %s",tilePath.c_str());

    std::string relativePath;
    for(unsigned int i=root.size(); i<tilePath.size(); ++i)
    {
        if (tilePath[i]=='/' || tilePath[i]=='\\') relativePath += "../" ;
    }

    relativePath += setname;
    relativePath += std::string("/");
    relativePath += tilePath.substr(root.size(), std::string::npos);
    
    return relativePath;
}

osg::Node* CompositeDestination::createPagedLODScene()
{
    if (_children.empty() && _tiles.empty()) return 0;
    
    if (_children.empty() && _tiles.size()==1) return _tiles.front()->createScene();
    
    if (_tiles.empty() && _children.size()==1) return _children.front()->createPagedLODScene();
    
    if (_type==GROUP)
    {
        osg::Group* group = new osg::Group;
        for(TileList::iterator titr=_tiles.begin();
            titr!=_tiles.end();
            ++titr)
        {
            osg::Node* node = (*titr)->createScene();
            if (node) group->addChild(node);
        }

        // handle chilren
        for(ChildList::iterator citr=_children.begin();
            citr!=_children.end();
            ++citr)
        {
            osg::Node* node = (*citr)->createScene();
            if (node) group->addChild(node);
        }
        return group;
    }

    // must be either a LOD or a PagedLOD

    typedef std::vector<osg::Node*>  NodeList;

    // collect all the local tiles
    NodeList tileNodes;
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        osg::Node* node = (*titr)->createScene();
        if (node) tileNodes.push_back(node);
    }

    float cutOffDistance = -FLT_MAX;
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        cutOffDistance = osg::maximum(cutOffDistance,(*citr)->_maxVisibleDistance);
    }


    osg::PagedLOD* pagedLOD = new osg::PagedLOD;
 
    float farDistance = _dataSet->getMaximumVisibleDistanceOfTopLevel();
    if (tileNodes.size()==1)
    {
        pagedLOD->addChild(tileNodes.front());
    }
    else if (tileNodes.size()>1)
    {
        osg::Group* group = new osg::Group;
        for(NodeList::iterator itr=tileNodes.begin();
            itr != tileNodes.end();
            ++itr)
        {
            group->addChild(*itr);
        }
        pagedLOD->addChild(group);
    }
    

    // find cluster culling callbacks on drawables and move them to the PagedLOD level.
    {
        CollectClusterCullingCallbacks collect;
        pagedLOD->accept(collect);

        if (!collect._callbackList.empty())
        {
            if (collect._callbackList.size()==1)
            {
                CollectClusterCullingCallbacks::Triple& triple = collect._callbackList.front();
            
                osg::Matrixd matrix = osg::computeLocalToWorld(triple._nodePath);
                
                triple._callback->transform(matrix);
                
                log(osg::INFO,"cluster culling matrix %f\t%f\t%f\t%f",matrix(0,0),matrix(0,1),matrix(0,2),matrix(0,3));
                log(osg::INFO,"                       %f\t%f\t%f\t%f",matrix(1,0),matrix(1,1),matrix(1,2),matrix(1,3));
                log(osg::INFO,"                       %f\t%f\t%f\t%f",matrix(2,0),matrix(2,1),matrix(2,2),matrix(2,3));
                log(osg::INFO,"                       %f\t%f\t%f\t%f",matrix(3,0),matrix(3,1),matrix(3,2),matrix(3,3));

                // moving cluster culling callback pagedLOD node.
                pagedLOD->setCullCallback(triple._callback);
                
                osg::Drawable* drawable = dynamic_cast<osg::Drawable*>(triple._object);
                if (drawable) drawable->setCullCallback(0);

                osg::Node* node = dynamic_cast<osg::Node*>(triple._object);
                if (node) node->setCullCallback(0);
            }
        }
    }
        
    cutOffDistance = osg::maximum(cutOffDistance,(float)(pagedLOD->getBound().radius()*_dataSet->getRadiusToMaxVisibleDistanceRatio()));
    
    pagedLOD->setRange(0,cutOffDistance,farDistance);
    
    pagedLOD->setFileName(1,getExternalSubTileName());
    pagedLOD->setRange(1,0,cutOffDistance);
    
    if (pagedLOD->getNumChildren()>0)
        pagedLOD->setCenter(pagedLOD->getBound().center());
    
    return pagedLOD;
}

osg::Node* CompositeDestination::createSubTileScene()
{
    if (_type==GROUP ||
        _children.empty() ||
        _tiles.empty()) return 0;

    // handle chilren
    typedef std::vector<osg::Node*>  NodeList;
    NodeList nodeList;
    for(ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        osg::Node* node = (*citr)->createPagedLODScene();
        if (node) nodeList.push_back(node);
    }

    if (nodeList.size()==1)
    {
        return nodeList.front();
    }
    else if (nodeList.size()>1)
    {
        osg::Group* group = new osg::Group;
        for(NodeList::iterator itr=nodeList.begin();
            itr!=nodeList.end();
            ++itr)
        {
            group->addChild(*itr);
        }
        return group;
    }
    else
    {
        return 0;
    }
}

void CompositeDestination::unrefSubTileData()
{
    for(CompositeDestination::ChildList::iterator citr=_children.begin();
        citr!=_children.end();
        ++citr)
    {
        (*citr)->unrefLocalData();
    }
}

void CompositeDestination::unrefLocalData()
{
    for(CompositeDestination::TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        DestinationTile* tile = titr->get();
        log(osg::INFO,"   unref tile level=%d X=%d Y=%d",tile->_level, tile->_tileX, tile->_tileY);
        tile->unrefData();
    }
}

DestinationTile::Sources CompositeDestination::getAllContributingSources()
{
    typedef std::set<Source*> SourceSet;
    SourceSet sourceSet;
    
    for(TileList::iterator titr=_tiles.begin();
        titr!=_tiles.end();
        ++titr)
    {
        DestinationTile* dt = titr->get();
        for(DestinationTile::Sources::iterator itr = dt->_sources.begin();
             itr != dt->_sources.end();
             ++itr)
        {
            sourceSet.insert(itr->get());
        }
    }
    
    return DestinationTile::Sources(sourceSet.begin(), sourceSet.end());
}
