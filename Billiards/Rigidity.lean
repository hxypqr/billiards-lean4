import Billiards.Angular
import Billiards.Bilinear
import Billiards.Energy

/-! The transport residual determines the missing derivative by weak convergence.
Two successive limits of the mixed graph identity identify its norm. -/
open Filter Topology
open scoped InnerProductSpace

namespace Billiards

namespace Energy.Modes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ω : ℝ} (m : Modes E ω) {w : E}

theorem energy_vanishes (h : HasSum m.u w) : ∀ j, m.a j = 0 := by
  apply Angular.rigidity m.logConvex
  have hu := tendsto_zero_iff_norm_tendsto_zero.mp h.summable.tendsto_cofinite_zero
  have hb := hu.const_mul |ω|
  rw [mul_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb m.nonneg m.bound

theorem reconstructed_eq_zero (h : HasSum m.u w) (hω : ω ≠ 0) : w = 0 := by
  have hz : m.u = fun _ => 0 := funext (m.zero_of_energy hω (m.energy_vanishes h))
  rw [hz] at h
  exact h.unique hasSum_zero

end Energy.Modes

namespace Bilinear.CriticalSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ω : ℝ} {x : ModeData E} (s : CriticalSequence x ω)

/-- Weak convergence of each mode of the transport error. -/
def SmallResidual : Prop :=
  ∀ j z, Tendsto (fun n => ⟪residual (s.approx n) ω j, z⟫_ℂ) atTop (𝓝 0)

theorem smallResidual_of_norm
    (h : ∀ j, Tendsto (fun n => residual (s.approx n) ω j) atTop (𝓝 0)) :
    s.SmallResidual := by
  intro j z
  simpa only [inner_zero_left] using
    (h j).inner (𝕜 := ℂ) (tendsto_const_nhds (x := z))

def lowering (x : ModeData E) (ω : ℝ) (j : ℤ) : E :=
  (Complex.I * (ω : ℂ)) • x.u (j - 1) - x.P (j - 2)

theorem weak_lowering (h : s.SmallResidual) (j : ℤ) (z : E) :
    Tendsto (fun n => ⟪(s.approx n).Q j, z⟫_ℂ) atTop (𝓝 ⟪lowering x ω j, z⟫_ℂ) := by
  have hu := (s.weak.u (j - 1) z).const_mul (starRingEnd ℂ (Complex.I * (ω : ℂ)))
  have ht := ((h (j - 2) z).add hu).sub (s.weak.P (j - 2) z)
  have hi : j - 2 + 1 = j - 1 := by omega
  simp only [residual, inner_sub_left, inner_add_left, inner_smul_left, hi,
    sub_add_cancel, add_sub_cancel_left, zero_add] at ht
  simpa only [lowering, inner_sub_left, inner_smul_left] using ht

/-- Freeze the first limit before moving the second input. -/
theorem equal_norm (h : s.SmallResidual) (j : ℤ) :
    ‖lowering x ω j‖ = ‖x.P j‖ := by
  have h₁ (k : ℕ) : ⟪lowering x ω j, (s.approx k).Q j⟫_ℂ =
      ⟪x.P j, (s.approx k).P j⟫_ℂ := by
    have hv := s.weak_lowering h j ((s.approx k).Q j)
    have hmix (i : ℕ) := (s.graph i k).equal j
    simp only [hmix] at hv
    exact tendsto_nhds_unique hv (s.weak.P j _)
  have h₂ (k : ℕ) : ⟪(s.approx k).Q j, lowering x ω j⟫_ℂ =
      ⟪(s.approx k).P j, x.P j⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h₁ k)
  have hv := s.weak_lowering h j (lowering x ω j)
  simp only [h₂] at hv
  have he := congrArg Complex.re (tendsto_nhds_unique hv (s.weak.P j (x.P j)))
  have hsq : ‖lowering x ω j‖ ^ 2 = ‖x.P j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact he
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

def toModes (h : s.SmallResidual) : Energy.Modes E ω where
  u := x.u
  P := x.P
  Q := lowering x ω
  a j := 2 * ‖x.P j‖
  pnorm _ := rfl
  qnorm j := by rw [s.equal_norm h j]
  endpoint := s.endpoint (fun _ => rfl)
  transport j := by
    have hidx : j + 1 - 2 = j - 1 := by omega
    simp only [lowering, add_sub_cancel_right, hidx, add_sub_cancel]

theorem limit_rigidity {w : E} (h : s.SmallResidual) (reconstruct : HasSum x.u w) :
    (∀ j, x.P j = 0 ∧ lowering x ω j = 0) ∧ (ω ≠ 0 → w = 0) := by
  let m := s.toModes h
  have hz := m.energy_vanishes reconstruct
  exact ⟨fun j => ⟨m.P_zero (hz j), m.Q_zero (hz j)⟩, m.reconstructed_eq_zero reconstruct⟩

end Bilinear.CriticalSequence

end Billiards
