import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Compact intertwiners and joint time eigenvectors

The Hilbert space in the weak mixing argument is the orthogonal complement of
the constants. We start with a nonzero compact operator commuting with the
unitaries. Constructing that operator from an invariant product kernel is a
separate step.
-/

noncomputable section

namespace Billiards.WeakMixing

open Module ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In a minimal nonzero finite-dimensional invariant subspace every member
of a commuting family acts by a scalar. The family may be uncountable. -/
theorem joint_eigenvector {ι : Type*} (U : ι → Module.End ℂ H)
    (hcomm : ∀ i j x, U i (U j x) = U j (U i x))
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (hV : V ≠ ⊥)
    (hinv : ∀ i x, x ∈ V → U i x ∈ V) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, U i x = c • x := by
  classical
  let P : ℕ → Prop := fun n => ∃ W : Submodule ℂ H,
    W ≤ V ∧ W ≠ ⊥ ∧ (∀ i x, x ∈ W → U i x ∈ W) ∧ finrank ℂ W = n
  have hp : ∃ n, P n := ⟨_, V, le_rfl, hV, hinv, rfl⟩
  obtain ⟨W, hWV, hW, hw, hdim⟩ := Nat.find_spec hp
  letI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWV
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨x, hWV hx, hne, fun i => ?_⟩
  let B : Module.End ℂ W := (U i).restrict (hw i)
  obtain ⟨c, hc⟩ := B.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let S := W ⊓ (U i).eigenspace c
  have hSW : S ≤ W := inf_le_left
  have hS : S ≠ ⊥ := by
    refine (Submodule.ne_bot_iff S).mpr ⟨v, ⟨v.property, ?_⟩, ?_⟩
    · exact Module.End.mem_eigenspace_iff.mpr
        (congrArg (fun w : W => (w : H)) hv.apply_eq_smul)
    · intro h
      exact hv.2 (Subtype.ext h)
  have hstable : ∀ j y, y ∈ S → U j y ∈ S := by
    intro j y hy
    refine ⟨hw j y hy.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [hcomm, Module.End.mem_eigenspace_iff.mp hy.2, map_smul]
  have hmin : finrank ℂ W ≤ finrank ℂ S := by
    rw [hdim]
    exact Nat.find_min' hp ⟨S, hSW.trans hWV, hS, hstable, rfl⟩
  have hxS : x ∈ S := (Submodule.eq_of_le_of_finrank_le hSW hmin).symm ▸ hx
  exact ⟨c, Module.End.mem_eigenspace_iff.mp hxS.2⟩

variable [CompleteSpace H]

/-- The compact operator need not be normal. Passing to its Gram operator
provides a nonzero finite-dimensional eigenspace preserved by every unitary. -/
theorem eigenvector_of_compact {ι : Type*} (U : ι → H ≃ₗᵢ[ℂ] H)
    (hcomm : ∀ i j x, U i (U j x) = U j (U i x))
    (K : H →L[ℂ] H) (hk : IsCompactOperator K) (hne : K ≠ 0)
    (hu : ∀ i x, K (U i x) = U i (K x)) :
    ∃ x : H, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, U i x = c • x := by
  let B := (adjoint K).comp K
  have hb : IsCompactOperator B := hk.clm_comp (adjoint K)
  have hsym : B.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪adjoint K (K x), y⟫_ℂ = ⟪x, adjoint K (K y)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  have hbne : B ≠ 0 := fun h => hne (adjoint_comp_self_eq_zero_iff.mp h)
  have hspec := (eq_zero_of_forall_hasEigenvalue_eq_zero hb hsym).not.mpr hbne
  push Not at hspec
  obtain ⟨c, hc, hc0⟩ := hspec
  let V := Module.End.eigenspace B.toLinearMap c
  letI : FiniteDimensional ℂ V := finite_dimensional_eigenspace hb c hc0
  have hV : V ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
  have hBU (i : ι) (x : H) : B (U i x) = U i (B x) := by
    apply ext_inner_right ℂ
    intro y
    obtain ⟨z, rfl⟩ := (U i).surjective y
    change ⟪adjoint K (K (U i x)), U i z⟫_ℂ = ⟪U i (adjoint K (K x)), U i z⟫_ℂ
    rw [adjoint_inner_left, hu, hu, (U i).inner_map_map,
      (U i).inner_map_map, adjoint_inner_left]
  let A : ι → Module.End ℂ H := fun i => (U i).toLinearEquiv.toLinearMap
  have hstable : ∀ i x, x ∈ V → A i x ∈ V := by
    intro i x hx
    have hx' : B x = c • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    change B (U i x) = c • U i x
    rw [hBU, hx', map_smul]
  obtain ⟨x, _, hx, he⟩ := joint_eigenvector A hcomm V hV hstable
  exact ⟨x, hx, he⟩

/-- A continuous unit-modulus character of the real time parameter is exponential.
Integrating over a translating interval first proves differentiability, avoiding
any choice of a logarithm. -/
theorem character_exp (χ : ℝ → ℂ) (hc : Continuous χ) (h0 : χ 0 = 1)
    (hadd : ∀ s t, χ (s + t) = χ s * χ t) (hn : ∀ t, ‖χ t‖ = 1) :
    ∃ ω : ℝ, ∀ t : ℝ, χ t = Complex.exp (Complex.I * ω * t) := by
  let F : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, χ u
  have hd (t : ℝ) : HasDerivAt F (χ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hT : ∃ T : ℝ, F T ≠ 0 := by
    by_contra! h
    have hd0 := hd 0
    rw [show F = fun _ => 0 from funext h, h0] at hd0
    exact one_ne_zero (hd0.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
  obtain ⟨T, ht⟩ := hT
  have shift (t : ℝ) : F (t + T) - F t = χ t * F T := by
    have h : χ t * F T = ∫ u in t..t + T, χ u := by
      unfold F
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [← hadd]
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    rw [h, sub_eq_iff_eq_add, add_comm (∫ u in t..t + T, χ u)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  let c := (χ T - 1) / F T
  have dχ (t : ℝ) : HasDerivAt χ (χ t * c) t := by
    have d₁ := (hd (t + T)).scomp t ((hasDerivAt_id' t).add_const T)
    have d₂ := (d₁.sub (hd t)).div_const (F T)
    have hid : (fun y => (F (y + T) - F y) / F T) = χ :=
      funext fun y => (div_eq_iff ht).mpr (shift y)
    simp only [Function.comp_def, one_smul, Pi.sub_apply] at d₂
    rw [hid, hadd t T] at d₂
    rw [show χ t * c = (χ t * χ T - χ t) / F T by unfold c; ring]
    exact d₂
  let g : ℝ → ℂ := fun t => χ t * Complex.exp (-(c * t))
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have h := (dχ t).mul (((hasDerivAt_id' t).ofReal_comp.const_mul c).neg.cexp)
    change HasDerivAt g _ t at h
    convert h using 1
    simp only [Complex.ofReal_one]
    ring
  have he (t : ℝ) : χ t = Complex.exp (c * t) := by
    have h := is_const_of_deriv_eq_zero (fun s => (dg s).differentiableAt)
      (fun s => (dg s).deriv) t 0
    apply (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp
    simpa [g, h0, Complex.exp_neg] using h
  have hc0 : c.re = 0 := by
    have h := hn 1
    rw [he, Complex.ofReal_one, mul_one, Complex.norm_exp, Real.exp_eq_one_iff] at h
    exact h
  have hci : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [hc0]
  exact ⟨c.im, fun t => by rw [he, ← hci]⟩

/-- A nonzero compact intertwiner for a strongly continuous one-parameter unitary
group yields an actual time eigenvector with real frequency. -/
theorem frequency_of_compact (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hcont : ∀ x, Continuous (fun t => U t x))
    (K : H →L[ℂ] H) (hk : IsCompactOperator K) (hne : K ≠ 0)
    (hu : ∀ t x, K (U t x) = U t (K x)) :
    ∃ (ω : ℝ) (x : H), x ≠ 0 ∧ ∀ t, U t x = Complex.exp (Complex.I * ω * t) • x := by
  have hcomm (s t : ℝ) (x : H) : U s (U t x) = U t (U s x) := by
    rw [← hadd, add_comm, hadd]
  obtain ⟨x, hx, he⟩ := eigenvector_of_compact U hcomm K hk hne hu
  choose χ hχ using he
  have hχ0 : χ 0 = 1 := by
    apply (smul_left_inj hx).mp
    rw [← hχ, h0, one_smul]
  have hχadd (s t : ℝ) : χ (s + t) = χ s * χ t := by
    apply (smul_left_inj hx).mp
    rw [← hχ, hadd, hχ t, map_smul, hχ s, smul_smul, mul_comm]
  have hχn (t : ℝ) : ‖χ t‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    rw [← norm_smul, ← hχ, (U t).norm_map, one_mul]
  have hχc : Continuous χ := by
    have hrepr : χ = fun t => ⟪x, U t x⟫_ℂ / ⟪x, x⟫_ℂ := by
      funext t
      rw [hχ, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hx)]
    rw [hrepr]
    exact (continuous_const.inner (𝕜 := ℂ) (hcont x)).div_const _
  obtain ⟨ω, hω⟩ := character_exp χ hχc hχ0 hχadd hχn
  exact ⟨ω, x, hx, fun t => by rw [hχ, hω]⟩

omit [CompleteSpace H] in
/-- The converse uses the rank-one operator with kernel x ⊗ x*. -/
theorem compact_of_eigenvector {ι : Type*} (U : ι → H ≃ₗᵢ[ℂ] H) {x : H}
    (hx : x ≠ 0) (he : ∀ i, ∃ c : ℂ, U i x = c • x) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ K ≠ 0 ∧ ∀ i y, K (U i y) = U i (K y) := by
  refine ⟨InnerProductSpace.rankOne ℂ x x, ?_, ?_, ?_⟩
  · have hid : IsCompactOperator (_root_.id : ℂ → ℂ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    rw [InnerProductSpace.rankOne_def']
    exact (hid.comp_clm (innerSL ℂ x)).clm_comp (toSpanSingleton ℂ x)
  · intro h
    have hzero := congrArg (fun K : H →L[ℂ] H => K x) h
    exact smul_ne_zero (inner_self_ne_zero.mpr hx : ⟪x, x⟫_ℂ ≠ 0) hx hzero
  · intro i y
    obtain ⟨c, hc⟩ := he i
    have hc' : (starRingEnd ℂ) c * c = 1 := by
      have h := (U i).inner_map_map x x
      rw [hc, inner_smul_left, inner_smul_right, ← mul_assoc] at h
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx : ⟪x, x⟫_ℂ ≠ 0)
        (h.trans (one_mul _).symm)
    have h := (U i).inner_map_map x y
    rw [hc, inner_smul_left] at h
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, hc,
      smul_smul, ← h, mul_right_comm, hc', one_mul]

/-- The operator-theoretic weak mixing criterion for a strongly continuous
unitary flow on the mean-zero space. -/
theorem compact_iff_frequency (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hcont : ∀ x, Continuous (fun t => U t x)) :
    (∃ K : H →L[ℂ] H, IsCompactOperator K ∧ K ≠ 0 ∧ ∀ t y, K (U t y) = U t (K y)) ↔
    ∃ (ω : ℝ) (x : H), x ≠ 0 ∧ ∀ t, U t x = Complex.exp (Complex.I * ω * t) • x := by
  constructor
  · rintro ⟨K, hk, hne, hu⟩
    exact frequency_of_compact U h0 hadd hcont K hk hne hu
  · rintro ⟨ω, x, hx, he⟩
    exact compact_of_eigenvector U hx (fun t => ⟨_, he t⟩)

/-- On the mean-zero Hilbert space, absence of eigenvectors at all frequencies
(including zero) forces every compact intertwiner to vanish. -/
theorem compact_eq_zero (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hcont : ∀ x, Continuous (fun t => U t x))
    (hspec : ∀ (ω : ℝ) (x : H), (∀ t, U t x = Complex.exp (Complex.I * ω * t) • x) → x = 0)
    (K : H →L[ℂ] H) (hk : IsCompactOperator K) (hu : ∀ t x, K (U t x) = U t (K x)) :
    K = 0 := by
  by_contra hne
  obtain ⟨ω, x, hx, he⟩ := frequency_of_compact U h0 hadd hcont K hk hne hu
  exact hx (hspec ω x he)

end Billiards.WeakMixing
