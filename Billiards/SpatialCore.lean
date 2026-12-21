import Billiards.FrameCut
import Billiards.WindowSections
import Billiards.WindowRotation
import Billiards.GraphApproximation

/-!
# The polytope criterion with the canonical chart restrictions

Restriction to each window is now fixed by the table. The remaining
derivative statement concerns ordinary spatial derivatives on compact
sets, with values in the L² space of frames.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped Billiards.Frame InnerProductSpace
namespace Billiards.Polytope.Presentation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    (T : Presentation Ω n c)

local notation "V" => Lp ℂ 2 (T.wall.measure T.seed)
local notation "basisE" => stdOrthonormalBasis ℝ E

/-- The two columns of a frame differentiate the same local representative. -/
def SpatialCore (K : Set (Graph.Jet V)) : Prop :=
  ∀ P : T.realize.panels, ∀ z ∈ K, ∀ A : Set E, IsCompact A → A ⊆ (T.window P).U →
    ∃ g : E → Frame.Fiber T.seed, ContDiff ℝ 1 g ∧ ∀ᵐ x ∂volume, x ∈ A →
      (T.window P).read T.inside T.bounded z.1 x = g x ∧
      (T.window P).read T.inside T.bounded z.2.1 x =
        ∑ j, Frame.coordinate T.seed Frame.continuous_first (basisE j)
          (fderiv ℝ g x (basisE j)) ∧
      (T.window P).read T.inside T.bounded z.2.2 x =
        ∑ j, Frame.coordinate T.seed Frame.continuous_second (basisE j)
          (fderiv ℝ g x (basisE j))

variable {L : ℝ}

/-- The chart operators and all a.e. evaluation laws are supplied here. -/
theorem criterion_of_spatial {L : ℝ} (hL : 0 ≤ L)
    (M : Smoothing (T.double_dynamics.flow 0)
      (Cutoff.projection (T.wall.measure T.seed) T.system.measurable_radius L) 0
      (T.model.action T.bounded))
    (hk : T.SpatialCore M.core) : Criterion n Ω T.billiard :=
  T.criterion hL M (fun P => ⟨(T.window P).read T.inside T.bounded, hk P⟩)
    (fun P => (T.window P).read_ae T.inside T.bounded)

/-- Reduce the result to approximation and analytic identities on the
supported class. Projection of a packet, invariance of cutoffs under
angular modes and evaluation of the sections are all derived. -/
theorem criterion_of_approximation {S D : ℝ → V →L[ℂ] V}
    {K : Submodule ℂ (Graph.Jet V)} {b : ℝ} (hL : 0 ≤ L) (hb : 0 < b)
    (B : GraphApproximation.Approximation (T.double_dynamics.flow 0)
      (Cutoff.projection (T.wall.measure T.seed) T.system.measurable_radius L) 0
      (T.model.action T.bounded) S D K)
    (hS : ∀ ε, 0 < ε → ∀ u, ‖S ε u‖ ≤ ‖u‖)
    (hD : ∀ ε, 0 < ε → ∀ u, ε * ‖D ε u‖ ≤ b * ‖u‖)
    {tests : Set V} (hd : Dense tests)
    (hs : ∀ y ∈ tests, Tendsto (fun ε => S ε y) (𝓝[>] 0) (𝓝 y))
    (hr : ∀ y ∈ tests, ∃ d : ℝ, ∀ ε, 0 < ε → ‖D ε y‖ ≤ d)
    (ha : ∀ ε, 0 < ε → ∀ t u, (T.model.action T.bounded).act t (S ε u) =
      S ε ((T.model.action T.bounded).act t u))
    (hsym : ∀ ε, 0 < ε → ∀ x ∈ B.smooth ε, ∀ y ∈ tests, ⟪S ε x, y⟫_ℂ = ⟪x, S ε y⟫_ℂ)
    (hint : ∀ ε, 0 < ε → ∀ δ, 0 < δ → ∀ x ∈ B.smooth ε, ∀ y ∈ B.smooth δ,
      ⟪S δ (D ε x), y⟫_ℂ = ⟪D δ (S ε x), y⟫_ℂ)
    (hrel : ∀ u ∈ K, ∀ w ∈ K, Graph.Relations u w)
    (hk : T.SpatialCore K) : Criterion n Ω T.billiard :=
  T.criterion_of_spatial hL (B.smoothing hb hS hD hd hs hr
    (AngularKernel.angular _ S ha) (T.supported L) hsym hint hrel) hk

end Billiards.Polytope.Presentation
