import Billiards.Bilinear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity

open Filter Topology
open scoped InnerProductSpace

/-!
# The ordered two-scale transfer in a complex Hilbert space

The input operators act on the base Hilbert space. The maps `A m k` represent
the interior derivative of the smoothed function followed by the angular
projection at cutoff m. They need not be derivatives across an artificial
boundary. The transfer rule is required only for the supported inputs in
the sequence, not for all pairs of vectors.
-/

namespace Billiards.Transfer

open Billiards.Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A uniform operator estimate extends convergence from a dense class. -/
theorem dense_zero (T : ℕ → E →L[ℂ] E) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n x, ‖T n x‖ ≤ C * ‖x‖) {D : Set E} (hd : Dense D)
    (ht : ∀ x ∈ D, Tendsto (fun n => T n x) atTop (𝓝 0))
    (x : E) : Tendsto (fun n => T n x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hd.exists_dist_lt x (show 0 < ε / 2 / C by positivity)
  rw [dist_eq_norm_sub, lt_div_iff₀ hC, mul_comm] at hxy
  filter_upwards [Metric.tendsto_nhds.mp (ht y hy) (ε / 2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have he := (hb n (x - y)).trans_lt hxy
  rw [map_sub] at he
  calc
    ‖T n x‖ ≤ ‖T n x - T n y‖ + ‖T n y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T n x - T n y) (T n y)
    _ < ε := by linarith only [he, hn]

/-- Data along the subsequence of regularizations, with `b i` denoting
the residual of the unsmoothed field `g i`. The graph, integration by parts,
local convolution estimates on tests and Fourier expansion remain inputs. -/
structure Data (x : ModeData E) (ω : ℝ) where
  δ : ℕ → ℝ
  pos : ∀ i, 0 < δ i
  shrink : Tendsto δ atTop (𝓝 0)
  B : ℝ
  Bpos : 0 < B
  C : ℝ
  Cpos : 0 < C
  g : ℕ → E
  v : E
  b : ℕ → E
  bound : ∀ i, ‖g i‖ ≤ B
  residual : ∀ i, ‖b i‖ ≤ B * δ i
  weak : ∀ z, Tendsto (fun i => ⟪g i, z⟫_ℂ) atTop (𝓝 ⟪v, z⟫_ℂ)
  S : ℕ → E →L[ℂ] E
  A : ℤ → ℕ → E →L[ℂ] E
  contraction : ∀ i y, ‖S i y‖ ≤ ‖y‖
  derivative : ∀ m i y, δ i * ‖A m i y‖ ≤ C * ‖y‖
  tests : Set E
  dense : Dense tests
  smooth : ∀ y ∈ tests, Tendsto (fun i => S i y) atTop (𝓝 y)
  regular : ∀ m y, y ∈ tests → ∃ K : ℝ, ∀ i, ‖A m i y‖ ≤ K
  symmetry : ∀ i z, ⟪S i (g i), z⟫_ℂ = ⟪g i, S i z⟫_ℂ
  exchange : ∀ m i k, ⟪A m i (g i), S k (b k)⟫_ℂ = ⟪A m k (S i (g i)), b k⟫_ℂ
  approx : ℕ → ModeData E
  graph : ∀ i k, Compatible (approx i) (approx k)
  decay : ∀ i, Decays (approx i)
  project : ℤ → E →L[ℂ] E
  projected : ∀ j i, (approx i).u j = project j (S i (g i))
  identified : ∀ j, x.u j = project j v
  weakP : ∀ j z, Tendsto (fun i => ⟪(approx i).P j, z⟫_ℂ) atTop (𝓝 ⟪x.P j, z⟫_ℂ)
  expansion : ∀ m i k, Tendsto (fun n : ℕ =>
      ∑ r ∈ Finset.range n, bulk (approx i) (approx k) ω (m + r)) atTop
    (𝓝 (⟪S i (b i), A m k (g k)⟫_ℂ + ⟪A m i (g i), S k (b k)⟫_ℂ))

namespace Data

variable {x : ModeData E} {ω : ℝ} (d : Data x ω)

/-- Strong approximation on all inputs from contraction and density. -/
theorem smooth_all (y : E) : Tendsto (fun i => d.S i y) atTop (𝓝 y) := by
  apply tendsto_sub_nhds_zero_iff.mp
  refine dense_zero (fun i => d.S i - ContinuousLinearMap.id ℂ E)
    (C := 2) (by norm_num) ?_ d.dense ?_ y
  · intro n z
    change ‖d.S n z - z‖ ≤ 2 * ‖z‖
    rw [two_mul]
    exact norm_sub_le_of_le (d.contraction n z) le_rfl
  · intro z hz
    exact tendsto_sub_nhds_zero_iff.mpr (d.smooth z hz)

/-- The scale factor cancels the operator growth and gives little-o on
each fixed vector by density. -/
theorem derivative_small (m : ℤ) (y : E) :
    Tendsto (fun i => d.δ i * ‖d.A m i y‖) atTop (𝓝 0) := by
  let T : ℕ → E →L[ℂ] E := fun i => (d.δ i : ℂ) • d.A m i
  have normT (i : ℕ) (z : E) : ‖T i z‖ = d.δ i * ‖d.A m i z‖ := by
    change ‖(d.δ i : ℂ) • d.A m i z‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (d.pos i)]
  have htest (z : E) (hz : z ∈ d.tests) : Tendsto (fun i => T i z) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := d.regular m z hz
    refine squeeze_zero_norm (a := fun i => d.δ i * K) ?_ ?_
    · intro i
      rw [normT]
      exact mul_le_mul_of_nonneg_left (hK i) (d.pos i).le
    · simpa only [zero_mul] using d.shrink.mul_const K
  have h := dense_zero T d.Cpos (fun i z => (normT i z).trans_le (d.derivative m i z))
    d.dense htest y
  simpa only [normT, norm_zero] using h.norm

/-- The residual of the smoothed fields tends strongly to zero. -/
theorem residual_zero : Tendsto (fun i => d.S i (d.b i)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun i => (d.contraction i (d.b i)).trans (d.residual i)) ?_
  simpa only [mul_zero] using d.shrink.const_mul d.B

/-- Use symmetry only against the supported input. -/
theorem smoothed_weak (z : E) :
    Tendsto (fun i => ⟪d.S i (d.g i), z⟫_ℂ) atTop (𝓝 ⟪d.v, z⟫_ℂ) := by
  have he : Tendsto (fun i => ⟪d.g i, d.S i z - z⟫_ℂ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => d.B * ‖d.S i z - z‖) ?_ ?_
    · intro i
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (d.bound i) (norm_nonneg _))
    · simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (d.smooth_all z)).const_mul d.B
  simp only [d.symmetry]
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using he.add (d.weak z)

/-- The transferred pairing becomes small only after replacing the fine
input by its fixed weak limit. -/
theorem small (m : ℤ) :
    Tendsto (fun k => ⟪d.A m k d.v, d.b k⟫_ℂ) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun k => d.B * (d.δ k * ‖d.A m k d.v‖)) ?_ ?_
  · intro k
    calc
      ‖⟪d.A m k d.v, d.b k⟫_ℂ‖ ≤ ‖d.A m k d.v‖ * ‖d.b k‖ := norm_inner_le_norm _ _
      _ ≤ ‖d.A m k d.v‖ * (d.B * d.δ k) :=
        mul_le_mul_of_nonneg_left (d.residual k) (norm_nonneg _)
      _ = _ := by ring
  · simpa only [mul_zero] using (d.derivative_small m d.v).const_mul d.B

variable [CompleteSpace E]

/-- A fixed bounded operator may be transferred to the test vector. -/
theorem weak_image (T : E →L[ℂ] E) (z : E) :
    Tendsto (fun i => ⟪T (d.S i (d.g i)), z⟫_ℂ) atTop (𝓝 ⟪T d.v, z⟫_ℂ) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using
    d.smoothed_weak ((ContinuousLinearMap.adjoint T) z)

/-- The fine limit at a fixed coarse scale. The potentially unbounded
derivative on the fine input is moved by the restricted exchange identity. -/
theorem transfer (m : ℤ) (k : ℕ) :
    Tendsto (fun i => ⟪d.S i (d.b i), d.A m k (d.g k)⟫_ℂ +
        ⟪d.A m i (d.g i), d.S k (d.b k)⟫_ℂ) atTop (𝓝 ⟪d.A m k d.v, d.b k⟫_ℂ) := by
  have h₁ := d.residual_zero.inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := d.A m k (d.g k)))
  have h₂ := d.weak_image (d.A m k) (d.b k)
  simp only [d.exchange]
  simpa only [inner_zero_left, zero_add] using h₁.add h₂

/-- Recover the Fourier coefficient weak limits without assuming them for
the smoothed fields themselves. The weak derivative limits are graph inputs. -/
theorem weakModes : WeakModes d.approx x where
  u j z := by
    simp only [d.projected, d.identified]
    exact d.weak_image (d.project j) z
  P := d.weakP

/-- Supply the ordered limits and all pairings for the bilinear theorem. -/
noncomputable def toCriticalSequence : CriticalSequence x ω where
  approx := d.approx
  graph := d.graph
  decay := d.decay
  weak := d.weakModes
  pairing m i k := ⟪d.S i (d.b i), d.A m k (d.g k)⟫_ℂ +
    ⟪d.A m i (d.g i), d.S k (d.b k)⟫_ℂ
  transferred m k := ⟪d.A m k d.v, d.b k⟫_ℂ
  expansion := d.expansion
  transfer := d.transfer
  small := d.small

include d

/-- The adjacent-mode energy identity follows from the transfer data. -/
theorem endpoint {a : ℤ → ℝ} (hp : ∀ j, 2 * ‖x.P j‖ = a j) (j : ℤ) :
    a (j - 1) ^ 2 + a j ^ 2 =
      4 * (⟪(Complex.I * (ω : ℂ)) • x.u j, x.P (j - 1)⟫_ℂ).re :=
  d.toCriticalSequence.endpoint hp j

end Data

end Billiards.Transfer
