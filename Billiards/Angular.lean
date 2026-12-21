import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Angular rigidity on the integer line

The discrete part of critical compactness in the polygon paper and of the angular
maximum principle in the polytope paper. We work with squared energies and
a supporting affine function. This also gives the quantitative propagation
estimate without dividing by a mode energy or assuming strict positivity.
-/

namespace Billiards.Angular

open Filter Topology

variable {a b : ℤ → ℝ}

/-- The geometric mean bound for mode norms implies discrete subharmonicity
of their squares. -/
theorem subharmonic_sq (hlog : ∀ j : ℤ, a j ^ 2 ≤ a (j - 1) * a (j + 1)) (j : ℤ) :
    2 * a j ^ 2 ≤ a (j - 1) ^ 2 + a (j + 1) ^ 2 := by
  linarith only [hlog j, sq_nonneg (a (j - 1) - a (j + 1))]

/-- The forward differences of a subharmonic sequence on ℤ are nondecreasing. -/
theorem monotone_difference (hb : ∀ j, 2 * b j ≤ b (j - 1) + b (j + 1)) :
    Monotone (fun j => b (j + 1) - b j) := by
  apply monotone_int_of_le_succ
  intro n
  have h := hb (n + 1)
  rw [add_sub_cancel_right] at h
  linarith only [h]

/-- A lower bound valid on both sides of a given mode. -/
theorem supporting_line (hb : ∀ j, 2 * b j ≤ b (j - 1) + b (j + 1)) (j k : ℤ) :
    b j + ((k : ℝ) - (j : ℝ)) * (b (j + 1) - b j) ≤ b k := by
  have hm := monotone_difference hb
  refine Int.inductionOn' k j ?_ ?_ ?_
  · simp
  · intro n hn ih
    rw [Int.cast_add, Int.cast_one]
    linarith only [ih, hm hn]
  · intro n hn ih
    rw [Int.cast_sub, Int.cast_one]
    have h : b (n - 1 + 1) - b (n - 1) ≤ b (j + 1) - b j :=
      hm (show n - 1 ≤ j by omega)
    rw [sub_add_cancel] at h
    linarith only [ih, h]

/-- Affine interpolation between two modes, in denominator-free form. -/
theorem interpolation (hb : ∀ j, 2 * b j ≤ b (j - 1) + b (j + 1))
    {k j l : ℤ} (hkj : k ≤ j) (hjl : j ≤ l) :
    ((l : ℝ) - k) * b j ≤ ((l : ℝ) - j) * b k + ((j : ℝ) - k) * b l := by
  have h₁ := mul_le_mul_of_nonneg_left (supporting_line hb j k)
    (sub_nonneg.mpr (Int.cast_le.mpr hjl : (j : ℝ) ≤ l))
  have h₂ := mul_le_mul_of_nonneg_left (supporting_line hb j l)
    (sub_nonneg.mpr (Int.cast_le.mpr hkj : (k : ℝ) ≤ j))
  linarith only [h₁, h₂]

/-- A positive term forces positivity throughout a nonnegative log-convex sequence. -/
theorem propagate_positive (hn : ∀ i, 0 ≤ b i)
    (hlog : ∀ i, b i ^ 2 ≤ b (i - 1) * b (i + 1)) {j : ℤ} (hj : 0 < b j)
    (k : ℤ) : 0 < b k := by
  refine Int.inductionOn' k j hj ?_ ?_
  · intro n _ ih
    exact pos_of_mul_pos_right ((sq_pos_of_pos ih).trans_le (hlog n)) (hn _)
  · intro n _ ih
    exact pos_of_mul_pos_left ((sq_pos_of_pos ih).trans_le (hlog n)) (hn _)

/-- Multiplicative interpolation for mode energies, including zero endpoints. -/
theorem geometric_interpolation (hn : ∀ i, 0 ≤ b i)
    (hlog : ∀ i, b i ^ 2 ≤ b (i - 1) * b (i + 1))
    {k j l : ℤ} (hkj : k < j) (hjl : j < l) :
    b j ≤ b k ^ (((l : ℝ) - j) / ((l : ℝ) - k)) *
      b l ^ (((j : ℝ) - k) / ((l : ℝ) - k)) := by
  by_cases hj : 0 < b j
  · have hp := propagate_positive hn hlog hj
    have h : ∀ i, 2 * Real.log (b i) ≤ Real.log (b (i - 1)) + Real.log (b (i + 1)) := by
      intro i
      have he := Real.log_le_log (sq_pos_of_pos (hp i)) (hlog i)
      rw [Real.log_pow, Real.log_mul (hp _).ne' (hp _).ne', Nat.cast_ofNat] at he
      exact he
    have hk := Real.rpow_pos_of_pos (hp k) (((l : ℝ) - j) / ((l : ℝ) - k))
    have hl := Real.rpow_pos_of_pos (hp l) (((j : ℝ) - k) / ((l : ℝ) - k))
    have hd : 0 < (l : ℝ) - k := sub_pos.mpr (Int.cast_lt.mpr (hkj.trans hjl))
    rw [← Real.log_le_log_iff hj (mul_pos hk hl), Real.log_mul hk.ne' hl.ne',
      Real.log_rpow (hp k), Real.log_rpow (hp l), div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, le_div_iff₀ hd, mul_comm]
    exact interpolation (b := fun i => Real.log (b i)) h hkj.le hjl.le
  · exact (le_of_not_gt hj).trans (mul_nonneg (Real.rpow_nonneg (hn k) _)
      (Real.rpow_nonneg (hn l) _))

/-- A central value within η of a local upper bound forces the endpoint
values to be within (h + 1)η. Only the immediate neighbors need an upper bound. -/
theorem near_maximum (hb : ∀ j, 2 * b j ≤ b (j - 1) + b (j + 1))
    {M η : ℝ} {j : ℤ} (hprev : b (j - 1) ≤ M) (hnext : b (j + 1) ≤ M)
    (hj : M - η ≤ b j) (h : ℕ) :
    M - (h + 1 : ℝ) * η ≤ b (j - h) ∧ M - (h + 1 : ℝ) * η ≤ b (j + h) := by
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  constructor
  · have ht := supporting_line hb j (j - h)
    rw [Int.cast_sub, Int.cast_natCast] at ht
    have hd : b (j + 1) - b j ≤ η := by linarith only [hnext, hj]
    linarith only [ht, hj, mul_le_mul_of_nonneg_left hd hh]
  · have ht := supporting_line hb j (j + h)
    rw [Int.cast_add, Int.cast_natCast] at ht
    have hd : -η ≤ b (j + 1) - b j := by linarith only [hb j, hprev, hj]
    linarith only [ht, hj, mul_le_mul_of_nonneg_left hd hh]

/-- A subharmonic sequence approaching zero at both ends is nonpositive. -/
theorem maximum_principle (hb : ∀ j, 2 * b j ≤ b (j - 1) + b (j + 1))
    (hdec : Tendsto b cofinite (𝓝 0)) (j : ℤ) : b j ≤ 0 := by
  by_contra! hj
  have hv : ∀ᶠ k in cofinite, b k < b j := hdec.eventually (gt_mem_nhds hj)
  obtain ⟨k, hkj, hk⟩ :=
    ((eventually_lt_atBot j).and (hv.filter_mono atBot_le_cofinite)).exists
  obtain ⟨l, hjl, hl⟩ :=
    ((eventually_gt_atTop j).and (hv.filter_mono atTop_le_cofinite)).exists
  have h₁ := mul_lt_mul_of_pos_left hk (sub_pos.mpr (Int.cast_lt.mpr hjl : (j : ℝ) < l))
  have h₂ := mul_lt_mul_of_pos_left hl (sub_pos.mpr (Int.cast_lt.mpr hkj : (k : ℝ) < j))
  linarith only [interpolation hb hkj.le hjl.le, h₁, h₂]

/-- The common rigidity argument, with decay formulated for squared energies. -/
theorem rigidity_of_sq_decay (hlog : ∀ j : ℤ, a j ^ 2 ≤ a (j - 1) * a (j + 1))
    (hdec : Tendsto (fun j => a j ^ 2) cofinite (𝓝 0)) : ∀ j, a j = 0 := by
  intro j
  have h := maximum_principle (b := fun i => a i ^ 2) (subharmonic_sq hlog) hdec j
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

/-- Log convexity and decay of the individual modes imply their vanishing. -/
theorem rigidity (hlog : ∀ j : ℤ, a j ^ 2 ≤ a (j - 1) * a (j + 1))
    (hdec : Tendsto a cofinite (𝓝 0)) : ∀ j, a j = 0 := by
  apply rigidity_of_sq_decay hlog
  simpa using hdec.pow 2

/-- Parseval form of angular rigidity. -/
theorem rigidity_of_summable_sq (hlog : ∀ j : ℤ, a j ^ 2 ≤ a (j - 1) * a (j + 1))
    (hsum : Summable (fun j => a j ^ 2)) : ∀ j, a j = 0 :=
  rigidity_of_sq_decay hlog hsum.tendsto_cofinite_zero

/-- The completed squares can be summed without an a priori summability
assumption on the mode gradients or the residuals. Here `u` records the mode
norms and `r` the norms of the defects in the first-order identities. -/
theorem sum_squares {u r : ℤ → ℝ} {ω : ℝ}
    (hsq : ∀ j, a j ^ 2 + r j ^ 2 = ω ^ 2 * u j ^ 2)
    (hu : Summable (fun j => u j ^ 2)) :
    Summable (fun j => a j ^ 2) ∧ Summable (fun j => r j ^ 2) ∧
      (∑' j, a j ^ 2) + (∑' j, r j ^ 2) = ω ^ 2 * ∑' j, u j ^ 2 := by
  have ha : Summable (fun j => a j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by
      rw [← hsq j]
      exact le_add_of_nonneg_right (sq_nonneg _)) (hu.mul_left (ω ^ 2))
  have hr : Summable (fun j => r j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by
      rw [← hsq j]
      exact le_add_of_nonneg_left (sq_nonneg _)) (hu.mul_left (ω ^ 2))
  refine ⟨ha, hr, ?_⟩
  rw [← ha.tsum_add hr, ← hu.tsum_mul_left (ω ^ 2)]
  exact tsum_congr hsq

/-- In the summed-squares argument, the transport direction exhausts the
entire frequency budget. The transverse norm `y` and each residual vanish. -/
theorem energy_exhaustion {u r : ℤ → ℝ} {ω y : ℝ}
    (hsq : ∀ j, a j ^ 2 + r j ^ 2 = ω ^ 2 * u j ^ 2)
    (hu : Summable (fun j => u j ^ 2))
    (hgraph : ω ^ 2 * (∑' j, u j ^ 2) + y ^ 2 ≤ ∑' j, a j ^ 2) :
    y = 0 ∧ ∀ j, r j = 0 := by
  obtain ⟨_, hr, he⟩ := sum_squares hsq hu
  have hr₀ : 0 ≤ ∑' j, r j ^ 2 := tsum_nonneg (fun j => sq_nonneg _)
  constructor
  · apply sq_eq_zero_iff.mp
    linarith only [hr₀, hgraph, he, sq_nonneg y]
  · intro j
    have hj := hr.le_tsum j (fun k _ => sq_nonneg _)
    apply sq_eq_zero_iff.mp
    linarith only [hj, hgraph, he, sq_nonneg y, sq_nonneg (r j)]

/-- Equal norms two modes apart cannot persist in a nonzero square-summable family. -/
theorem two_periodic_zero (hper : ∀ i : ℤ, a (i + 1) = a (i - 1))
    (hsum : Summable (fun j => a j ^ 2)) (j : ℤ) : a j = 0 := by
  have hi : Function.Injective (fun n : ℕ => j + 2 * (n : ℤ)) := by
    intro m n h
    dsimp at h
    omega
  have hrep (n : ℕ) : a (j + 2 * (n : ℤ)) = a j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := hper (j + 2 * (n : ℤ) + 1)
      rw [add_sub_cancel_right, ih] at hp
      rw [show j + 2 * ((n + 1 : ℕ) : ℤ) = j + 2 * (n : ℤ) + 1 + 1 by omega]
      exact hp
  have hc : Summable (fun _ : ℕ => a j ^ 2) :=
    (hsum.comp_injective hi).congr (fun n => congrArg (fun x : ℝ => x ^ 2) (hrep n))
  exact sq_eq_zero_iff.mp ((summable_const_iff _).mp hc)

end Billiards.Angular
