import Billiards.Angular
import Billiards.AngularKernel
import Billiards.Applications
import Billiards.Assembly
import Billiards.AtlasAction
import Billiards.Averages
import Billiards.Bilinear
import Billiards.Billiard
import Billiards.BundleKernel
import Billiards.Calculus
import Billiards.Clearance
import Billiards.Compactness
import Billiards.Compass
import Billiards.Cone
import Billiards.ConeAtlas
import Billiards.ConeCore
import Billiards.Conical
import Billiards.Continuation
import Billiards.Covariance
import Billiards.Cutoff
import Billiards.Development
import Billiards.Double
import Billiards.Energy
import Billiards.Exchange
import Billiards.FaceRay
import Billiards.Facet
import Billiards.FacetFlight
import Billiards.Factor
import Billiards.Field
import Billiards.FlatControl
import Billiards.FlatLaunch
import Billiards.Fourier
import Billiards.Frame
import Billiards.FrameAction
import Billiards.FrameChart
import Billiards.FrameCut
import Billiards.FrameDescent
import Billiards.FrameFold
import Billiards.FrameMoment
import Billiards.FrameSection
import Billiards.FrameSpace
import Billiards.FrameSymmetry
import Billiards.Graph
import Billiards.GraphApproximation
import Billiards.Grid
import Billiards.Holonomy
import Billiards.Horizontal
import Billiards.Interior
import Billiards.InteriorBall
import Billiards.Invariants
import Billiards.Itineraries
import Billiards.Jets
import Billiards.Kernel
import Billiards.Koopman
import Billiards.Lift
import Billiards.Literature
import Billiards.LocalAnalysis
import Billiards.LocalConstancy
import Billiards.LocalFlight
import Billiards.Main
import Billiards.MeanZero
import Billiards.Mesh
import Billiards.Mixing
import Billiards.Mollifier
import Billiards.Overlap
import Billiards.Panel
import Billiards.PanelChange
import Billiards.PanelCore
import Billiards.PanelCover
import Billiards.PanelDeck
import Billiards.PanelFold
import Billiards.PanelMetric
import Billiards.Parallel
import Billiards.PartialFlight
import Billiards.Patching
import Billiards.PhaseExtension
import Billiards.Piston
import Billiards.PlaneDevelopment
import Billiards.Polygon
import Billiards.PolygonAtlas
import Billiards.PolygonCharts
import Billiards.PolygonCore
import Billiards.PolygonFlow
import Billiards.PolygonRegularity
import Billiards.PolygonSpace
import Billiards.PolygonTable
import Billiards.Polyhedron
import Billiards.Polytope
import Billiards.PolytopeCore
import Billiards.PolytopeFlow
import Billiards.PolytopeModel
import Billiards.Product
import Billiards.Projection
import Billiards.RadialChange
import Billiards.Realization
import Billiards.Reflection
import Billiards.Regular
import Billiards.RegularFaces
import Billiards.Return
import Billiards.Rigidity
import Billiards.Rotation
import Billiards.Schur
import Billiards.Seam
import Billiards.SectionExistence
import Billiards.SectionNorm
import Billiards.Sections
import Billiards.Skeleton
import Billiards.Smoothing
import Billiards.Spatial
import Billiards.SpatialCore
import Billiards.Spectral
import Billiards.Spectrum
import Billiards.Sphere
import Billiards.Support
import Billiards.Surface
import Billiards.Survival
import Billiards.Tail
import Billiards.Theorems
import Billiards.Transfer
import Billiards.Tubes
import Billiards.Twist
import Billiards.Velocity
import Billiards.Vertices
import Billiards.WallFlow
import Billiards.WallMeasure
import Billiards.WallTopology
import Billiards.WallTransitions
import Billiards.WallVolume
import Billiards.WeakMixing
import Billiards.Window
import Billiards.WindowAtlas
import Billiards.WindowRead
import Billiards.WindowRotation
import Billiards.WindowSections
import Billiards.ZeroJet

/-! Import the checked analysis and geometry modules for both papers. -/

namespace Billiards

universe u
variable {α : Type u}

/-- Exchange the copies while preserving the base point. -/
def swapCopies (p : α × Bool) : α × Bool := (p.1, !p.2)

@[simp] theorem swapCopies_twice (p : α × Bool) :
    swapCopies (swapCopies p) = p := by
  obtain ⟨x, b⟩ := p
  cases b <;> rfl

theorem swapCopies_ne_self (p : α × Bool) : swapCopies p ≠ p := by
  obtain ⟨x, b⟩ := p
  cases b <;> intro h <;> cases h

end Billiards
