import Billiards.Averages
import Billiards.Rigidity
import Billiards.Transfer

/-! # Local operator hypotheses for the angular proof

A packet consists of a supported input at a positive radius and its generator
derivative. All analytic identities here concern regularized inputs.
-/

open Filter Topology
open scoped InnerProductSpace
noncomputable section

namespace Billiards
open Averages Bilinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Packet (F : Flow E) (cut : ℝ → E →L[ℝ] E) where
  r : ℝ
  pos : 0 < r
  g : E
  b : E
  supp : cut r g = 0
  deriv : HasDerivAt (fun t => F.op (-t) g) b 0

/-- Local identities. The operator A is the angular tail of the interior
derivative, evaluated after smoothing at its given radius. -/
structure Calculus (F : Flow E) (cut : ℝ → E →L[ℝ] E) (ω : ℝ) where
  proj : ℤ → E →L[ℂ] E
  reconstruct : ∀ v, HasSum (fun j => proj j v) v
  orth : ∀ j v w, ⟪proj j v, proj j w⟫_ℂ = ⟪v, proj j w⟫_ℂ
  S : ℝ → E →L[ℂ] E
  A : ℤ → ℝ → E →L[ℂ] E
  C : ℝ
  Cpos : 0 < C
  contraction : ∀ r, 0 < r → ∀ v, ‖S r v‖ ≤ ‖v‖
  gradient : ∀ m r, 0 < r → ∀ v, r * ‖A m r v‖ ≤ C * ‖v‖
  tests : Set E
  dense : Dense tests
  smooth : ∀ y ∈ tests, Tendsto (fun r => S r y) (𝓝[>] 0) (𝓝 y)
  regular : ∀ m y, y ∈ tests → ∃ K : ℝ, ∀ r, 0 < r → ‖A m r y‖ ≤ K
  symmetry : ∀ (p : Packet F cut) z, ⟪S p.r p.g, z⟫_ℂ = ⟪p.g, S p.r z⟫_ℂ
  exchange : ∀ m (p q : Packet F cut),
    ⟪A m p.r p.g, S q.r q.b⟫_ℂ = ⟪A m q.r (S p.r p.g), q.b⟫_ℂ
  modes : Packet F cut → ModeData E
  graph : ∀ p q, Compatible (modes p) (modes q)
  tail : ∀ p, Tendsto (modes p).P atTop (𝓝 0)
  projected : ∀ p j, (modes p).u j = proj j (S p.r p.g)
  commute : ∀ p j, residual (modes p) ω j = proj (j + 1) (S p.r p.b)
  split : ∀ p m j, proj (j + 1) (A m p.r p.g) =
    if m ≤ j then multiplier (modes p) j else 0

namespace Calculus
variable {F : Flow E} {cut : ℝ → E →L[ℝ] E} {ω : ℝ} (D : Calculus F cut ω)

theorem proj_norm (j : ℤ) (v : E) : ‖D.proj j v‖ ≤ ‖v‖ := by
  by_cases h : D.proj j v = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), D.orth]
  exact re_inner_le_norm _ _

theorem decay (p : Packet F cut) : Decays (D.modes p) := by
  refine ⟨?_, D.tail p⟩
  have he : (D.modes p).u = fun j => D.proj j (D.S p.r p.g) := funext (D.projected p)
  rw [he]
  exact (D.reconstruct _).summable.tendsto_cofinite_zero.mono_left atTop_le_cofinite

theorem resolution (v w : E) :
    HasSum (fun j => ⟪D.proj j v, D.proj j w⟫_ℂ) ⟪v, w⟫_ℂ := by
  simp only [D.orth]
  exact (innerSL ℂ v).hasSum (D.reconstruct w)

/-- Convert the two Fourier pairings to a tail sum, including the
index shift. No assumption about convergence of differentiated limits. -/
theorem expansion (m : ℤ) (p q : Packet F cut) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        bulk (D.modes p) (D.modes q) ω (m + k)) atTop
      (𝓝 (⟪D.S p.r p.b, D.A m q.r q.g⟫_ℂ + ⟪D.A m p.r p.g, D.S q.r q.b⟫_ℂ)) := by
  let term (i : ℤ) :=
    ⟪D.proj i (D.S p.r p.b), D.proj i (D.A m q.r q.g)⟫_ℂ +
    ⟪D.proj i (D.A m p.r p.g), D.proj i (D.S q.r q.b)⟫_ℂ
  let embed : ℕ → ℤ := fun k => m + (k : ℤ) + 1
  have hinj : Function.Injective embed := by
    intro a b h
    dsimp [embed] at h
    omega
  have hz : ∀ i ∉ Set.range embed, term i = 0 := by
    intro i hi
    have hlo : ¬ m ≤ i - 1 := by
      intro h
      exact hi ⟨(i - 1 - m).toNat, by dsimp [embed]; omega⟩
    have zero (a : Packet F cut) : D.proj i (D.A m a.r a.g) = 0 := by
      simpa only [sub_add_cancel, if_neg hlo] using D.split a m (i - 1)
    simp only [term, zero, inner_zero_left, inner_zero_right, add_zero]
  have ht := (hinj.hasSum_iff hz).mpr ((D.resolution _ _).add (D.resolution _ _))
  have he (k : ℕ) : (term ∘ embed) k = bulk (D.modes p) (D.modes q) ω (m + k) := by
    simp only [term, Function.comp_apply, embed, D.split, if_pos (show m ≤ m + (k : ℤ) by omega),
      bulk, D.commute]
  simpa only [he] using ht.tendsto_sum_nat

end Calculus
end Billiards
