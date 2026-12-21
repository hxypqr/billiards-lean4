import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Energy estimates for the projected transport equation

This is the common Hilbert space calculation in the polygon and polytope arguments.
The adjacent identity and projected transport equation are inputs. The results do not
presuppose summability or decay of the energy sequence.
-/

open scoped InnerProductSpace

namespace Billiards.Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The square-completion step only needs one adjacent-mode identity. -/
theorem complete_square {v p : E} {a b : ℝ}
    (hp : 2 * ‖p‖ = a) (he : a ^ 2 + b ^ 2 = 4 * (⟪v, p⟫_ℂ).re) :
    b ^ 2 + ‖(2 : ℂ) • p - v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_ofNat, hp,
    inner_smul_right]
  change b ^ 2 + (‖v‖ ^ 2 - 2 * (2 * ⟪v, p⟫_ℂ).re + a ^ 2) = ‖v‖ ^ 2
  rw [two_mul (⟪v, p⟫_ℂ), Complex.add_re]
  linarith only [he]

/-- The data required after the weak limit and the projection onto each mode.
The indices are centered at the output mode of the transport equation.
Here `P j` and `Q j` denote the *images* of the mode `u j`. -/
structure Modes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ω : ℝ) where
  u : ℤ → E
  P : ℤ → E
  Q : ℤ → E
  a : ℤ → ℝ
  pnorm : ∀ j, 2 * ‖P j‖ = a j
  qnorm : ∀ j, 2 * ‖Q j‖ = a j
  endpoint : ∀ j, a (j - 1) ^ 2 + a j ^ 2 =
    4 * (⟪(Complex.I * (ω : ℂ)) • u j, P (j - 1)⟫_ℂ).re
  transport : ∀ j, (Complex.I * (ω : ℂ)) • u j = P (j - 1) + Q (j + 1)

namespace Modes

variable {ω : ℝ} (m : Modes E ω)

theorem nonneg (j : ℤ) : 0 ≤ m.a j := by
  rw [← m.pnorm j]
  exact mul_nonneg zero_le_two (norm_nonneg _)

/-- The square identities A:square and B:square, with no summation over modes. -/
theorem square (j : ℤ) :
    m.a j ^ 2 + ‖(2 : ℂ) • m.P (j - 1) - (Complex.I * (ω : ℂ)) • m.u j‖ ^ 2 =
      ω ^ 2 * ‖m.u j‖ ^ 2 := by
  rw [complete_square (m.pnorm (j - 1)) (m.endpoint j), norm_smul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem bound (j : ℤ) : m.a j ≤ |ω| * ‖m.u j‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg ω) (norm_nonneg _))
  rw [mul_pow, sq_abs, ← m.square j]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Projected transport cancels the left mode's contribution exactly. -/
theorem cross (j : ℤ) :
    m.a j ^ 2 = 4 * (⟪m.Q (j + 1), m.P (j - 1)⟫_ℂ).re := by
  have he := m.endpoint j
  rw [m.transport j, inner_add_left, Complex.add_re, ← m.pnorm (j - 1)] at he
  have hi : (⟪m.P (j - 1), m.P (j - 1)⟫_ℂ).re = ‖m.P (j - 1)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hi] at he
  linarith only [he]

theorem logConvex (j : ℤ) : m.a j ^ 2 ≤ m.a (j - 1) * m.a (j + 1) := by
  rw [m.cross j, ← m.pnorm (j - 1), ← m.qnorm (j + 1)]
  have hc : (⟪m.Q (j + 1), m.P (j - 1)⟫_ℂ).re ≤ ‖m.Q (j + 1)‖ * ‖m.P (j - 1)‖ :=
    re_inner_le_norm (𝕜 := ℂ) _ _
  linarith only [hc]

theorem P_zero {j : ℤ} (h : m.a j = 0) : m.P j = 0 := by
  apply norm_eq_zero.mp
  linarith only [m.pnorm j, h]

theorem Q_zero {j : ℤ} (h : m.a j = 0) : m.Q j = 0 := by
  apply norm_eq_zero.mp
  linarith only [m.qnorm j, h]

theorem zero_of_energy (hω : ω ≠ 0) (h : ∀ j, m.a j = 0) (j : ℤ) : m.u j = 0 := by
  have ht := m.transport j
  rw [m.P_zero (h _), m.Q_zero (h _), add_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))

end Modes

end Billiards.Energy
