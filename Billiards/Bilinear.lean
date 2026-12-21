import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Adjacent modes and the mixed bilinear identity

The hypotheses here are the mixed integration-by-parts rules and the equality
of the mixed energies of the raising and lowering derivatives. We prove the
cancellation in the Fourier sums of A:bilinear and B:bilinear. The two boundary
terms are retained on finite intervals. The upper one vanishes for decaying
modes. No convergence of a product of weak limits is used.

Mathlib conjugates the first argument. Thus the identities below are the complex
conjugates of the corresponding identities with the first slot linear.
-/

open Filter Topology
open scoped InnerProductSpace

namespace Billiards.Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Fourier coefficients and the images of each coefficient under P and Q. -/
structure ModeData (E : Type*) where
  u : ℤ → E
  P : ℤ → E
  Q : ℤ → E

/-- Mixed graph identities needed for the pair of input functions. -/
structure Compatible (x y : ModeData E) : Prop where
  equal : ∀ j, ⟪x.Q j, y.Q j⟫_ℂ = ⟪x.P j, y.P j⟫_ℂ
  adjP : ∀ j, ⟪x.u j, y.Q (j + 1)⟫_ℂ = -⟪x.P j, y.u (j + 1)⟫_ℂ
  adjQ : ∀ j, ⟪x.Q (j + 1), y.u j⟫_ℂ = -⟪x.u (j + 1), y.P j⟫_ℂ

variable (x y : ModeData E) (ω : ℝ)

/-- The frequency term surviving at the lower endpoint. -/
def spectral (j : ℤ) : ℂ :=
  ⟪(Complex.I * (ω : ℂ)) • x.u (j + 1), y.P j⟫_ℂ +
  ⟪x.P j, (Complex.I * (ω : ℂ)) • y.u (j + 1)⟫_ℂ

/-- Half the paired gradient energy of modes j and j + 1. -/
def adjacent (j : ℤ) : ℂ :=
  2 * (⟪x.P j, y.P j⟫_ℂ + ⟪x.P (j + 1), y.P (j + 1)⟫_ℂ)

/-- The mixed flux at the cutoff j. -/
def flux (j : ℤ) : ℂ := adjacent x y j - spectral x y ω j

/-- The mode j + 1 of the shifted transport derivative. -/
def residual (j : ℤ) : E :=
  x.P j + x.Q (j + 2) - (Complex.I * (ω : ℂ)) • x.u (j + 1)

/-- The mode j + 1 of the multiplier, when the cutoff is at most j. -/
def multiplier (j : ℤ) : E := x.P j - x.Q (j + 2)

/-- One summand of the pair of bulk inner products. -/
def bulk (j : ℤ) : ℂ :=
  ⟪residual x ω j, multiplier y j⟫_ℂ + ⟪multiplier x j, residual y ω j⟫_ℂ

variable {x y}

/-- Commuting the derivatives across the inner products moves the frequency
contribution by one mode. The derivative contribution shifts by two modes. -/
theorem bulk_eq_flux_sub (h : Compatible x y) (j : ℤ) :
    bulk x y ω j = flux x y ω j - flux x y ω (j + 1) := by
  have hi : j + 1 + 1 = j + 2 := by ring
  have hp := h.adjP (j + 1)
  have hq := h.adjQ (j + 1)
  rw [hi] at hp hq
  simp only [bulk, residual, multiplier, flux, adjacent, spectral, hi,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
    hp, hq, h.equal]
  ring

/-- Exact finite interval identity with no decay hypothesis. -/
theorem finite_flux (h : Compatible x y) (m : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, bulk x y ω (m + k) =
      flux x y ω m - flux x y ω (m + n) := by
  simpa only [bulk_eq_flux_sub ω h, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
    add_assoc] using Finset.sum_range_sub' (fun k : ℕ => flux x y ω (m + k)) n

/-- It suffices that the fields and the raising derivatives tend to zero
at the positive end of the angular axis. -/
def Decays (x : ModeData E) : Prop :=
  Tendsto x.u atTop (𝓝 0) ∧ Tendsto x.P atTop (𝓝 0)

theorem flux_tendsto_zero (hx : Decays x) (hy : Decays y) :
    Tendsto (flux x y ω) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℤ => j + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have h₁ := hx.2.inner (𝕜 := ℂ) hy.2
  have h₂ := (hx.2.comp ht).inner (𝕜 := ℂ) (hy.2.comp ht)
  have h₃ := ((hx.1.comp ht).const_smul (Complex.I * (ω : ℂ))).inner (𝕜 := ℂ) hy.2
  have h₄ := hx.2.inner (𝕜 := ℂ) ((hy.1.comp ht).const_smul (Complex.I * (ω : ℂ)))
  change Tendsto (fun j => flux x y ω j) atTop (𝓝 0)
  simpa [Function.comp_def, flux, adjacent, spectral] using
    (((h₁.add h₂).const_mul (2 : ℂ)).sub (h₃.add h₄))

/-- The mixed bilinear identity in angular coordinates. Finite upper
cutoffs converge to the adjacent energy minus the spectral boundary term. -/
theorem mixed_tail (h : Compatible x y) (hx : Decays x) (hy : Decays y) (m : ℤ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, bulk x y ω (m + k)) atTop
      (𝓝 (adjacent x y m - spectral x y ω m)) := by
  have ht : Tendsto (fun n : ℕ => m + (n : ℤ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop m tendsto_natCast_atTop_atTop
  have hu := (flux_tendsto_zero ω hx hy).comp ht
  have hv := (tendsto_const_nhds (x := flux x y ω m)).sub hu
  simp only [sub_zero, Function.comp_def] at hv
  simp only [finite_flux ω h]
  exact hv

/-- Identify any limit of the bulk sums, in particular the value obtained
by pairing the square-integrable projected tails. -/
theorem adjacent_identity (h : Compatible x y) (hx : Decays x) (hy : Decays y)
    (m : ℤ) {L : ℂ}
    (hL : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, bulk x y ω (m + k)) atTop (𝓝 L)) :
    adjacent x y m = L + spectral x y ω m :=
  sub_eq_iff_eq_add.mp (tendsto_nhds_unique (mixed_tail ω h hx hy m) hL)

/-- Weak convergence on each fixed mode. Only the function and the raising
derivative occur in the endpoint form. -/
structure WeakModes (f : ℕ → ModeData E) (x : ModeData E) : Prop where
  u : ∀ j z, Tendsto (fun n => ⟪(f n).u j, z⟫_ℂ) atTop (𝓝 ⟪x.u j, z⟫_ℂ)
  P : ∀ j z, Tendsto (fun n => ⟪(f n).P j, z⟫_ℂ) atTop (𝓝 ⟪x.P j, z⟫_ℂ)

variable {f : ℕ → ModeData E}

theorem flux_left (h : WeakModes f x) (z : ModeData E) (m : ℤ) :
    Tendsto (fun n => flux (f n) z ω m) atTop (𝓝 (flux x z ω m)) := by
  have h₁ := ((h.P m (z.P m)).add (h.P (m + 1) (z.P (m + 1)))).const_mul (2 : ℂ)
  have h₂ := (h.u (m + 1) (z.P m)).const_mul (starRingEnd ℂ (Complex.I * (ω : ℂ)))
  have h₃ := h.P m ((Complex.I * (ω : ℂ)) • z.u (m + 1))
  simp only [flux, adjacent, spectral, inner_smul_left]
  exact h₁.sub (h₂.add h₃)

theorem flux_conj (x y : ModeData E) (m : ℤ) :
    star (flux x y ω m) = flux y x ω m := by
  simp only [flux, adjacent, spectral, ← starRingEnd_apply, map_sub, map_mul, map_add,
    map_ofNat, inner_conj_symm]
  ring

theorem flux_right (h : WeakModes f x) (z : ModeData E) (m : ℤ) :
    Tendsto (fun n => flux z (f n) ω m) atTop (𝓝 (flux z x ω m)) := by
  simpa only [flux_conj] using (flux_left ω h z m).star

/-- Analytic inputs to the two-scale argument. The i-limit is at fixed k.
There is no joint or diagonal limit assumption, nor a decay assumption on
the derivatives of the limiting field. -/
structure CriticalSequence (x : ModeData E) (ω : ℝ) where
  approx : ℕ → ModeData E
  graph : ∀ i k, Compatible (approx i) (approx k)
  decay : ∀ i, Decays (approx i)
  weak : WeakModes approx x
  pairing : ℤ → ℕ → ℕ → ℂ
  transferred : ℤ → ℕ → ℂ
  expansion : ∀ m i k, Tendsto (fun n : ℕ =>
      ∑ r ∈ Finset.range n, bulk (approx i) (approx k) ω (m + r)) atTop
    (𝓝 (pairing m i k))
  transfer : ∀ m k, Tendsto (fun i => pairing m i k) atTop (𝓝 (transferred m k))
  small : ∀ m, Tendsto (transferred m) atTop (𝓝 0)

namespace CriticalSequence

variable {ω : ℝ} (s : CriticalSequence x ω)

/-- First let the fine scale tend to zero, with the coarse input fixed. -/
theorem coarse_identity (m : ℤ) (k : ℕ) :
    flux x (s.approx k) ω m = s.transferred m k := by
  have h := flux_left ω s.weak (s.approx k) m
  have hpair (i : ℕ) : flux (s.approx i) (s.approx k) ω m = s.pairing m i k :=
    tendsto_nhds_unique
      (mixed_tail ω (s.graph i k) (s.decay i) (s.decay k) m)
      (s.expansion m i k)
  simp only [hpair] at h
  exact tendsto_nhds_unique h (s.transfer m k)

include s

/-- Only now let the coarse radius vanish. -/
theorem flux_zero (m : ℤ) : flux x x ω m = 0 := by
  have h := flux_right ω s.weak x m
  simp only [s.coarse_identity] at h
  exact tendsto_nhds_unique h (s.small m)

/-- The adjacent identity on the limiting field, in the indexing convention
of `Billiards.Energy.Modes`. -/
theorem endpoint {a : ℤ → ℝ} (hp : ∀ j, 2 * ‖x.P j‖ = a j) (j : ℤ) :
    a (j - 1) ^ 2 + a j ^ 2 =
      4 * (⟪(Complex.I * (ω : ℂ)) • x.u j, x.P (j - 1)⟫_ℂ).re := by
  have h := congrArg Complex.re (sub_eq_zero.mp (s.flux_zero (j - 1)))
  have hinner (k : ℤ) : (⟪x.P k, x.P k⟫_ℂ).re = ‖x.P k‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hsymm (v p : E) : (⟪p, v⟫_ℂ).re = (⟪v, p⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) p v
  simp only [adjacent, spectral, sub_add_cancel, two_mul, Complex.add_re, hinner] at h
  rw [hsymm (p := x.P (j - 1))] at h
  rw [← hp (j - 1), ← hp j]
  linarith only [h]

end CriticalSequence

end Billiards.Bilinear
