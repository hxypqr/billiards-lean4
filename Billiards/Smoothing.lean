import Billiards.Jets
import Billiards.Tail
import Billiards.Support

/-!
# From local smoothing and rotation to the angular calculus

Only one transverse derivative operator is needed at each scale. Higher
angular tails are constructed by Fourier projection. The exchange formula
uses symmetry on supported vectors and interior commutation, so no global
self-adjointness of a truncated kernel is required.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Billiards
open Averages Fourier Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} [Fact (0 < T)] {F : Flow E} {cut : ℝ → E →L[ℝ] E} {ω : ℝ}

/-- The data to check in regular charts. Here D is -i times the transverse
derivative of the smoothed function, evaluated on the regular region. -/
structure Smoothing (F : Flow E) (cut : ℝ → E →L[ℝ] E) (ω : ℝ) (R : Action T E) where
  S : ℝ → E →L[ℂ] E
  D : ℝ → E →L[ℂ] E
  C : ℝ
  pos : 0 < C
  contraction : ∀ r, 0 < r → ∀ v, ‖S r v‖ ≤ ‖v‖
  gradient : ∀ r, 0 < r → ∀ v, r * ‖D r v‖ ≤ C * ‖v‖
  tests : Set E
  dense : Dense tests
  smooth : ∀ y ∈ tests, Tendsto (fun r => S r y) (𝓝[>] 0) (𝓝 y)
  regular : ∀ y ∈ tests, ∃ K : ℝ, ∀ r, 0 < r → ‖D r y‖ ≤ K
  angular : ∀ r, 0 < r → ∀ j v, R.proj j (S r v) = S r (R.proj j v)
  supported : ∀ r, 0 < r → ∀ j v, cut r v = 0 → cut r (R.proj j v) = 0
  symmetry : ∀ r, 0 < r → ∀ v, cut r v = 0 → ∀ z, ⟪S r v, z⟫_ℂ = ⟪v, S r z⟫_ℂ
  interior : ∀ (p : Packet F cut) r, 0 < r → ∀ z, cut r z = 0 →
    ⟪S r (D p.r p.g), z⟫_ℂ = ⟪D r (S p.r p.g), z⟫_ℂ
  core : Set (Jet E)
  relations : ∀ a ∈ core, ∀ b ∈ core, Relations a b
  membership : ∀ (p : Packet F cut) j,
    (Jets.Input.mk (S p.r p.g) (S p.r p.b) (D p.r p.g)).jet R ω j ∈ closure core

namespace Smoothing

variable [CompleteSpace E] {R : Action T E} (M : Smoothing F cut ω R)

include M in
theorem tail_supported {r : ℝ} (hr : 0 < r) (m : ℤ) {v : E} (h : cut r v = 0) :
    cut r (R.tail m v) = 0 := by
  have hs := (cut r).hasSum (R.tail_hasSum m v)
  have hz : ∀ j : ℤ, cut r (if m < j then R.proj j v else 0) = 0 := by
    intro j
    split
    · exact M.supported r hr j v h
    · exact map_zero _
  simp only [hz] at hs
  exact hs.unique hasSum_zero

theorem exchange (p q : Packet F cut) (hb : cut q.r q.b = 0) (m : ℤ) :
    ⟪R.tail m (M.D p.r p.g), M.S q.r q.b⟫_ℂ =
      ⟪R.tail m (M.D q.r (M.S p.r p.g)), q.b⟫_ℂ := by
  have h := M.tail_supported q.pos m hb
  rw [R.tail_symm, R.tail_commute m _ (M.angular q.r q.pos), R.tail_symm]
  rw [← M.interior p q.r q.pos _ h, ← inner_conj_symm, M.symmetry q.r q.pos _ h,
    inner_conj_symm]

/-- The abstract calculus follows from the smoothing data and preservation
of support by the time derivative. -/
def calculus (hb : ∀ p : Packet F cut, cut p.r p.b = 0) : Calculus F cut ω where
  proj := R.proj
  reconstruct := R.reconstruct
  orth := R.orth
  S := M.S
  A m r := (R.tail m).comp (M.D r)
  C := M.C
  Cpos := M.pos
  contraction := M.contraction
  gradient m r hr v := (mul_le_mul_of_nonneg_left (R.tail_norm m _) hr.le).trans
    (M.gradient r hr v)
  tests := M.tests
  dense := M.dense
  smooth := M.smooth
  regular m y hy := by
    obtain ⟨K, hk⟩ := M.regular y hy
    exact ⟨K, fun r hr => (R.tail_norm m _).trans (hk r hr)⟩
  symmetry p := M.symmetry p.r p.pos p.g p.supp
  exchange m p q := M.exchange p q (hb q) m
  modes p := (Jets.Input.mk (M.S p.r p.g) (M.S p.r p.b) (M.D p.r p.g)).coefficients R ω
  graph p q := Jets.Input.compatible R ω M.relations (M.membership p) (M.membership q)
  tail p := Jets.Input.decay R _ ω
  projected _ _ := rfl
  commute p j := Jets.Input.transport R _ ω j
  split p m j := by
    rw [ContinuousLinearMap.comp_apply, R.proj_tail, Jets.Input.transverse]
    simp only [show m < j + 1 ↔ m ≤ j by omega]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}
    {D : Koopman.Dynamics μ φ} {r : X → ℝ} {hr : Measurable r} {L : ℝ}

/-- In the Koopman setting the support condition on the derivative is automatic. -/
def koopman {R : Action T (Lp ℂ 2 μ)}
    (N : Smoothing (D.flow ω) (Cutoff.projection μ hr L) ω R) :
    Calculus (D.flow ω) (Cutoff.projection μ hr L) ω :=
  N.calculus fun p => p.support_derivative

end Smoothing
end Billiards
