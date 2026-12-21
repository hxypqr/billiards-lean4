import Billiards.Bilinear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Single-scale control and extraction across angular modes

At equal scales, the derivative cost is compensated by the residual.
This yields one bound for each mode, without any summable majorant.
The diagonal step uses the countable product of weak-star compact balls
and the complex Riesz representation theorem.
-/

open Filter Topology
open scoped InnerProductSpace

namespace Billiards.Compactness

open Billiards.Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The adjacent inequality of the single-scale argument. The residual `r`
and the multiplier output `p` are paired before taking a limit in scale. -/
theorem single_scale {x : ModeData E} {ω B C δ : ℝ} {r p : E} {m : ℤ}
    (hB : 0 < B) (hC : 0 < C) (hδ : 0 < δ) (hg : Compatible x x) (hd : Decays x)
    (hu : ‖x.u (m + 1)‖ ≤ B) (hr : ‖r‖ ≤ B * δ) (hp : δ * ‖p‖ ≤ C * B)
    (hexp : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, bulk x x ω (m + k)) atTop
      (𝓝 (⟪r, p⟫_ℂ + ⟪p, r⟫_ℂ))) :
    ((2 * ‖x.P m‖) ^ 2 + (2 * ‖x.P (m + 1)‖) ^ 2) / 2 ≤
      2 * C * B ^ 2 + |ω| * B * (2 * ‖x.P m‖) := by
  have hid := congrArg Complex.re (adjacent_identity ω hg hd hd m hexp)
  have hself (v : E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hsym (v w : E) : (⟪w, v⟫_ℂ).re = (⟪v, w⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) w v
  simp only [adjacent, spectral, two_mul, Complex.add_re, hself] at hid
  rw [hsym r p, hsym _ (x.P m)] at hid
  have hpair : (⟪r, p⟫_ℂ).re ≤ C * B ^ 2 := by
    calc
      _ ≤ ‖r‖ * ‖p‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ = (δ * ‖p‖) * (‖r‖ / δ) := by
        rw [div_eq_inv_mul, mul_mul_mul_comm, mul_inv_cancel₀ hδ.ne', one_mul, mul_comm]
      _ ≤ (C * B) * B := mul_le_mul hp ((div_le_iff₀ hδ).mpr hr)
        (div_nonneg (norm_nonneg _) hδ.le) (mul_nonneg hC.le hB.le)
      _ = _ := by ring
  have hspectral : (⟪(Complex.I * (ω : ℂ)) • x.u (m + 1), x.P m⟫_ℂ).re ≤
      |ω| * B * ‖x.P m‖ := by
    calc
      _ ≤ ‖(Complex.I * (ω : ℂ)) • x.u (m + 1)‖ * ‖x.P m‖ :=
        re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ _ := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (norm_nonneg _)
  linarith only [hid, hpair, hspectral]

/-- Completing the square gives a radius independent of the scale and mode. -/
theorem individual_bound {p q A t : ℝ}
    (h : ((2 * p) ^ 2 + (2 * q) ^ 2) / 2 ≤ 2 * A + t * (2 * p)) :
    p ≤ A + t ^ 2 + 1 := by
  linarith only [h, sq_nonneg q, sq_nonneg (p - t), sq_nonneg (p - 1), sq_nonneg t]

/-- Uniform control of the raising derivative, derived from the bulk expansion. -/
theorem mode_bound {x : ModeData E} {ω B C δ : ℝ} {r p : E} {m : ℤ}
    (hB : 0 < B) (hC : 0 < C) (hδ : 0 < δ) (hg : Compatible x x) (hd : Decays x)
    (hu : ‖x.u (m + 1)‖ ≤ B) (hr : ‖r‖ ≤ B * δ) (hp : δ * ‖p‖ ≤ C * B)
    (hexp : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, bulk x x ω (m + k)) atTop
      (𝓝 (⟪r, p⟫_ℂ + ⟪p, r⟫_ℂ))) :
    ‖x.P m‖ ≤ C * B ^ 2 + (|ω| * B) ^ 2 + 1 := by
  have h := single_scale hB hC hδ hg hd hu hr hp hexp
  rw [mul_assoc 2 C] at h
  exact individual_bound h

/-- The single-scale bound with the input and residual measured *before*
smoothing. Here `πm` projects onto mode `m + 1`, and `A` includes smoothing. -/
theorem projected_mode_bound {x : ModeData E} {ω B C δ : ℝ} {g b : E} {m : ℤ}
    (S πm A : E →L[ℂ] E)
    (hB : 0 < B) (hC : 0 < C) (hδ : 0 < δ) (hg : Compatible x x) (hd : Decays x)
    (hproj : x.u (m + 1) = πm (S g))
    (hπ : ∀ y, ‖πm y‖ ≤ ‖y‖) (hS : ∀ y, ‖S y‖ ≤ ‖y‖)
    (hA : ∀ y, δ * ‖A y‖ ≤ C * ‖y‖) (hbound : ‖g‖ ≤ B) (hres : ‖b‖ ≤ B * δ)
    (hexp : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, bulk x x ω (m + k)) atTop
      (𝓝 (⟪S b, A g⟫_ℂ + ⟪A g, S b⟫_ℂ))) :
    ‖x.P m‖ ≤ C * B ^ 2 + (|ω| * B) ^ 2 + 1 := by
  apply mode_bound hB hC hδ hg hd _ ((hS b).trans hres)
    ((hA g).trans (mul_le_mul_of_nonneg_left hbound hC.le)) hexp
  rw [hproj]
  exact (hπ _).trans ((hS g).trans hbound)

/-- A closed linear graph is closed under simultaneous weak convergence
of the inputs and their derivative images. No continuity of an unbounded
derivative on the ambient space is needed. -/
theorem weak_closed_graph [CompleteSpace E] (G : ClosedSubmodule ℂ (WithLp 2 (E × E)))
    {u p : ℕ → E} {x y : E} (hg : ∀ n, WithLp.toLp 2 (u n, p n) ∈ G)
    (hu : ∀ z, Tendsto (fun n => ⟪u n, z⟫_ℂ) atTop (𝓝 ⟪x, z⟫_ℂ))
    (hp : ∀ z, Tendsto (fun n => ⟪p n, z⟫_ℂ) atTop (𝓝 ⟪y, z⟫_ℂ)) :
    WithLp.toLp 2 (x, y) ∈ G := by
  rw [← G.orthogonal_orthogonal_eq, ClosedSubmodule.mem_orthogonal']
  intro z hz
  have h₀ (n : ℕ) := (G.mem_orthogonal z).mp hz _ (hg n)
  simp only [WithLp.prod_inner_apply] at h₀ ⊢
  exact tendsto_nhds_unique_of_eventuallyEq ((hu z.ofLp.1).add (hp z.ofLp.2))
    tendsto_const_nhds (Eventually.of_forall h₀)

variable [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- A single subsequence for every index in a countable set. Each closed ball
has its own radius, so no summability or uniformity in the index is required. -/
theorem diagonal_of_bounds {ι : Type*} [Countable ι] {f : ℕ → ι → E} {M : ι → ℝ}
    (hb : ∀ n j, ‖f n j‖ ≤ M j) :
    ∃ (φ : ℕ → ℕ) (v : ι → E), StrictMono φ ∧
      ∀ j z, Tendsto (fun n => ⟪f (φ n) j, z⟫_ℂ) atTop (𝓝 ⟪v j, z⟫_ℂ) := by
  let K (j : ι) : Set (WeakDual ℂ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) (M j)
  have hc (j : ι) : IsCompact (K j) := WeakDual.isCompact_closedBall _ _
  letI (j : ι) : CompactSpace (K j) := isCompact_iff_compactSpace.mp (hc j)
  letI (j : ι) : TopologicalSpace.MetrizableSpace (K j) :=
    WeakDual.metrizable_of_isCompact ℂ E _ (hc j)
  let F (n : ℕ) (j : ι) : K j :=
    ⟨WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ E (f n j)), by
      unfold K
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
      exact hb n j⟩
  obtain ⟨L, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq F
  refine ⟨φ, fun j => (InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual (L j).val),
    hφ, ?_⟩
  intro j z
  rw [InnerProductSpace.toDual_symm_apply]
  have hj := tendsto_pi_nhds.mp hlim j
  exact ((WeakDual.eval_continuous z).tendsto (L j).val).comp
    ((continuous_subtype_val.tendsto (L j)).comp hj)

/-- Diagonal extraction for the integer Fourier modes. -/
theorem diagonal {f : ℕ → ℤ → E} {M : ℝ} (hb : ∀ n j, ‖f n j‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : ℤ → E), StrictMono φ ∧
      ∀ j z, Tendsto (fun n => ⟪f (φ n) j, z⟫_ℂ) atTop (𝓝 ⟪v j, z⟫_ℂ) :=
  diagonal_of_bounds (M := fun _ => M) hb

/-- Identify every extracted derivative as a graph value at the prescribed
weak limit of its Fourier mode. -/
theorem diagonal_graph {f : ℕ → ModeData E} {M : ℤ → ℝ} {x : ℤ → E}
    (G : ℤ → ClosedSubmodule ℂ (WithLp 2 (E × E)))
    (hg : ∀ n j, WithLp.toLp 2 ((f n).u j, (f n).P j) ∈ G j)
    (hu : ∀ j z, Tendsto (fun n => ⟪(f n).u j, z⟫_ℂ) atTop (𝓝 ⟪x j, z⟫_ℂ))
    (hb : ∀ n j, ‖(f n).P j‖ ≤ M j) :
    ∃ (φ : ℕ → ℕ) (v : ℤ → E), StrictMono φ ∧
      (∀ j z, Tendsto (fun n => ⟪(f (φ n)).P j, z⟫_ℂ) atTop (𝓝 ⟪v j, z⟫_ℂ)) ∧
      ∀ j, WithLp.toLp 2 (x j, v j) ∈ G j := by
  obtain ⟨φ, v, hφ, hv⟩ := diagonal_of_bounds (f := fun n => (f n).P) hb
  refine ⟨φ, v, hφ, hv, fun j => ?_⟩
  exact weak_closed_graph (G j) (u := fun n => (f (φ n)).u j) (p := fun n => (f (φ n)).P j)
    (fun n => hg (φ n) j) (fun z => (hu j z).comp hφ.tendsto_atTop) (hv j)

end Billiards.Compactness

