import Billiards.Fourier
import Billiards.Graph
import Billiards.Calculus

/-!
# Reconstructing the derivative modes

Given a smoothed vector, its smoothed transport residual and its transverse
derivative times -i, construct all the angular jets. Taking graph limits
will only require the two integration-by-parts identities and the mixed
derivative identity on a common smooth core.
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace Billiards.Jets
open Fourier Graph Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} [Fact (0 < T)] (R : Action T E)

/-- Value, transport residual, and minus i times the transverse
derivative applied to the smoothed input. -/
structure Input (E : Type*) where
  u : E
  b : E
  d : E

namespace Input
variable (z : Input E) (ω : ℝ)

def X := z.b + (Complex.I * (ω : ℂ)) • z.u

def coefficients : ModeData E where
  u j := R.proj j z.u
  P j := (2 : ℂ)⁻¹ • R.proj (j + 1) (z.X ω + z.d)
  Q j := (2 : ℂ)⁻¹ • R.proj (j - 1) (z.X ω - z.d)

def jet (j : ℤ) : Jet E :=
  let M := z.coefficients R ω
  (M.u j, M.P j + M.Q j, Complex.I • (M.P j - M.Q j))

theorem transport (j : ℤ) :
    residual (z.coefficients R ω) ω j = R.proj (j + 1) z.b := by
  simp only [Bilinear.residual, coefficients, X, show j + 2 - 1 = j + 1 by omega,
    map_add, map_sub, map_smul]
  module

theorem transverse (j : ℤ) :
    multiplier (z.coefficients R ω) j = R.proj (j + 1) z.d := by
  simp only [multiplier, coefficients, show j + 2 - 1 = j + 1 by omega,
    map_add, map_sub]
  module

theorem modes_jet : modes (z.jet R ω) = z.coefficients R ω := by
  have hP (v w : E) : (2 : ℂ)⁻¹ • ((v + w) - Complex.I • (Complex.I • (v - w))) = v := by
    rw [smul_smul, Complex.I_mul_I]
    module
  have hQ (v w : E) : (2 : ℂ)⁻¹ • ((v + w) + Complex.I • (Complex.I • (v - w))) = w := by
    rw [smul_smul, Complex.I_mul_I]
    module
  simp only [modes, jet, P, Q, hP, hQ]

theorem decay [CompleteSpace E] : Tendsto (z.coefficients R ω).P atTop (𝓝 0) := by
  have h := (R.reconstruct (z.X ω + z.d)).summable.tendsto_cofinite_zero
  have h' : Tendsto (fun j : ℤ => j + 1) atTop cofinite :=
    (tendsto_atTop_add_const_right atTop 1 (tendsto_id (α := ℤ))).mono_right atTop_le_cofinite
  simpa only [coefficients, smul_zero, Function.comp_def] using
    (h.comp h').const_smul ((2 : ℂ)⁻¹)

theorem compatible {s : Set (Jet E)} (h : ∀ a ∈ s, ∀ b ∈ s, Relations a b)
    {x y : Input E} (hx : ∀ j, x.jet R ω j ∈ closure s)
    (hy : ∀ j, y.jet R ω j ∈ closure s) :
    Compatible (x.coefficients R ω) (y.coefficients R ω) := by
  rw [← x.modes_jet R ω, ← y.modes_jet R ω]
  exact compatible_of_relations fun i j => Graph.extend h ⟨_, hx i⟩ ⟨_, hy j⟩

end Input
end Billiards.Jets
