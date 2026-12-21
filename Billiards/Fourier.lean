import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Linarith

/-!
# Angular projection for a circle action

We take Fourier coefficients of a strongly continuous unitary orbit. A scalar
matrix coefficient and the Fourier basis of the additive circle give
unconditional reconstruction in the original Hilbert norm. The action can
come from a frame rotation without a global choice of angular coordinates.
-/

noncomputable section

namespace Billiards.Fourier

open Filter Topology MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate

/-- An isometric circle action with strong continuity in the angular variable. -/
structure Action (T : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  act : AddCircle T → E ≃ₗᵢ[ℂ] E
  zero : ∀ v, act 0 v = v
  add : ∀ t u v, act (t + u) v = act t (act u v)
  cont : ∀ v, Continuous (fun t => act t v)

namespace Action

variable {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (R : Action T E)

private theorem integrable_orbit (v : E) :
    Integrable (fun t => R.act t v) haarAddCircle :=
  (R.cont v).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem coeff_norm_le (j : ℤ) (v : E) :
    ‖fourierCoeff (fun t => R.act t v) j‖ ≤ ‖v‖ := by
  unfold fourierCoeff
  have h : ∀ᵐ t ∂haarAddCircle, ‖fourier (-j) t • R.act t v‖ ≤ ‖v‖ := by
    apply Eventually.of_forall
    intro t
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, (R.act t).norm_map]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

/-- Projection onto angular weight j, as a bounded operator. -/
def proj (j : ℤ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    ({ toFun := fun v => fourierCoeff (fun t => R.act t v) j
       map_add' := by
         intro v w
         simp only [map_add]
         exact congrFun (fourierCoeff.add (R.integrable_orbit v) (R.integrable_orbit w)) j
       map_smul' := by
         intro c v
         simp only [map_smul]
         exact fourierCoeff.const_smul (fun t => R.act t v) c j } : E →ₗ[ℂ] E)
    1 (fun v => by rw [one_mul]; exact R.coeff_norm_le j v)

theorem proj_apply (j : ℤ) (v : E) :
    R.proj j v = fourierCoeff (fun t => R.act t v) j := rfl

theorem norm_le (j : ℤ) (v : E) : ‖R.proj j v‖ ≤ ‖v‖ :=
  R.coeff_norm_le j v

theorem opNorm_le (j : ℤ) : ‖R.proj j‖ ≤ 1 :=
  (R.proj j).opNorm_le_bound zero_le_one (fun v => by rw [one_mul]; exact R.norm_le j v)

variable [CompleteSpace E]

/-- Translation in the angular variable acts by the j-th character. -/
theorem weight (j : ℤ) (v : E) (s : AddCircle T) :
    R.act s (R.proj j v) = fourier j s • R.proj j v := by
  let A : E →L[ℂ] E := (R.act s).toContinuousLinearEquiv.toContinuousLinearMap
  let f : AddCircle T → E := fun t => fourier (-j) t • R.act t v
  have hf : Integrable f haarAddCircle := (R.integrable_orbit v).fourier_smul (-j)
  change A (∫ t, f t ∂haarAddCircle) = fourier j s • (∫ t, f t ∂haarAddCircle)
  rw [← A.integral_comp_comm hf, ← integral_add_left_eq_self f s, ← integral_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  have hm : fourier (-j) (s + t) = fourier (-j) s * fourier (-j) t := by
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  change R.act s (fourier (-j) t • R.act t v) = fourier j s •
    (fourier (-j) (s + t) • R.act (s + t) v)
  rw [map_smul, ← R.add, smul_smul, hm, ← mul_assoc, ← fourier_add, add_neg_cancel,
    fourier_zero, one_mul]

theorem inner_proj (j : ℤ) (v w : E) :
    ⟪v, R.proj j w⟫_ℂ = fourierCoeff (fun t => ⟪v, R.act t w⟫_ℂ) j := by
  rw [R.proj_apply, fourierCoeff, ← integral_inner ((R.integrable_orbit w).fourier_smul (-j))]
  simp only [fourierCoeff, inner_smul_right, smul_eq_mul]

/-- Orthogonality with the j-th projection, expressed by matrix coefficients. -/
theorem orth_delta (j k : ℤ) (v w : E) :
    ⟪R.proj j v, R.proj k w⟫_ℂ = if j = k then ⟪R.proj j v, w⟫_ℂ else 0 := by
  have h (t : AddCircle T) :
      ⟪R.proj j v, R.act t w⟫_ℂ = ⟪R.proj j v, w⟫_ℂ * fourier j t := by
    have ht := (R.act t).inner_map_map (R.proj j v) w
    rw [R.weight, inner_smul_left, ← fourier_neg] at ht
    rw [← ht, mul_right_comm, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]
  rw [R.inner_proj]
  simp_rw [h]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases h : j = k
  · subst k
    simp
  · simp [h, Ne.symm h]

/-- The orthogonality identity used in `Calculus.orth`. -/
theorem orth (j : ℤ) (v w : E) : ⟪R.proj j v, R.proj j w⟫_ℂ = ⟪v, R.proj j w⟫_ℂ := by
  rw [← inner_conj_symm, R.orth_delta, if_pos rfl, inner_conj_symm]

/-- Exact energy of the error after keeping any finite set of weights. -/
theorem finite_error (v : E) (S : Finset ℤ) :
    ‖v - ∑ j ∈ S, R.proj j v‖ ^ 2 = ‖v‖ ^ 2 - ∑ j ∈ S, ‖R.proj j v‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hz : ⟪∑ j ∈ S, R.proj j v, R.proj i v⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun j hj => by
        rw [R.orth_delta, if_neg (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (R.proj i v), ← sub_sub,
      norm_sub_sq (𝕜 := ℂ), inner_sub_left, hz, sub_zero, ← R.orth, inner_self_eq_norm_sq, ih]
    ring

/-- The scalar matrix coefficient has summable Fourier coefficients by Bessel's
inequality. Pointwise Fourier inversion at the identity yields Parseval. -/
theorem parseval (v : E) : HasSum (fun j => ‖R.proj j v‖ ^ 2) (‖v‖ ^ 2) := by
  have hs : Summable (fun j => ‖R.proj j v‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := ‖v‖ ^ 2) (fun S => ?_)
    exact sub_nonneg.mp ((R.finite_error v S) ▸
      (sq_nonneg ‖v - ∑ j ∈ S, R.proj j v‖))
  let f : C(AddCircle T, ℂ) := ⟨fun t => ⟪v, R.act t v⟫_ℂ,
    continuous_const.inner (𝕜 := ℂ) (R.cont v)⟩
  have hcoeff : fourierCoeff ⇑f = (fun j => ((‖R.proj j v‖ ^ 2 : ℝ) : ℂ)) := by
    funext j
    change fourierCoeff (fun t => ⟪v, R.act t v⟫_ℂ) j = _
    rw [← R.inner_proj, ← R.orth, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hf : Summable (fourierCoeff ⇑f) := by
    rw [hcoeff]
    exact Complex.summable_ofReal.mpr hs
  have h := has_pointwise_sum_fourier_series_of_summable (f := f) hf 0
  have hzero : f 0 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪v, R.act 0 v⟫_ℂ = _
    rw [R.zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  simp only [hzero, hcoeff, fourier_eval_zero, smul_eq_mul, mul_one] at h
  exact Complex.hasSum_ofReal.mp h

/-- Unconditional L² reconstruction, in the form required by `Calculus`. -/
theorem reconstruct (v : E) : HasSum (fun j => R.proj j v) v := by
  have h : Tendsto (fun S : Finset ℤ => ∑ j ∈ S, ‖R.proj j v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) :=
    R.parseval v
  have hd := ((tendsto_const_nhds (x := ‖v‖ ^ 2)).sub h).sqrt
  simp only [sub_self, Real.sqrt_zero, ← R.finite_error, Real.sqrt_sq (norm_nonneg _)] at hd
  change Tendsto (fun S : Finset ℤ => ∑ j ∈ S, R.proj j v) atTop (𝓝 v)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_sub_rev] using hd

/-- A vector of pure weight k has exactly one Fourier component. -/
theorem proj_of_weight {k : ℤ} {v : E} (hv : ∀ t, R.act t v = fourier k t • v) (j : ℤ) :
    R.proj j v = if j = k then v else 0 := by
  rw [R.proj_apply, fourierCoeff]
  simp_rw [hv, smul_smul]
  rw [integral_smul_const]
  change fourierCoeff (T := T) (fourier k) j • v = _
  rw [fourierCoeff_fourier]
  by_cases h : j = k
  · subst k
    simp
  · simp [h]

theorem proj_proj (j k : ℤ) (v : E) :
    R.proj j (R.proj k v) = if j = k then R.proj k v else 0 :=
  R.proj_of_weight (R.weight k v) j

/-- A bounded operator transforming by weight k shifts the angular label by k.
The untwisted case is invariance under equivariant changes of coordinates. -/
theorem shift {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (S : Action T F) (U : E →L[ℂ] F) (k : ℤ)
    (h : ∀ t v, S.act t (U v) = fourier k t • U (R.act t v)) (j : ℤ) (v : E) :
    S.proj (j + k) (U v) = U (R.proj j v) := by
  rw [S.proj_apply, R.proj_apply, fourierCoeff, fourierCoeff,
    ← U.integral_comp_comm ((R.integrable_orbit v).fourier_smul (-j))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [h, smul_smul, ← fourier_add, show -(j + k) + k = -j by omega, map_smul]

/-- Rotating the frame before extracting a mode only changes its phase. -/
theorem proj_rotate (j : ℤ) (v : E) (s : AddCircle T) :
    R.proj j (R.act s v) = fourier j s • R.proj j v := by
  let U : E →L[ℂ] E := (R.act s).toContinuousLinearEquiv.toContinuousLinearMap
  have h (t : AddCircle T) (w : E) : R.act t (U w) = fourier 0 t • U (R.act t w) := by
    change R.act t (R.act s w) = fourier 0 t • R.act s (R.act t w)
    rw [fourier_zero, one_smul, ← R.add, add_comm, R.add]
  have he := R.shift R U 0 h j v
  rw [add_zero] at he
  exact he.trans (R.weight j v s)

end Action

section PhaseSpace

variable {T : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable (φ : AddCircle T → X → X) (hp : ∀ t, MeasurePreserving (φ t) μ μ)
  (hzero : ∀ᵐ x ∂μ, φ 0 x = x)
  (hadd : ∀ s t, ∀ᵐ x ∂μ, φ (s + t) x = φ s (φ t x))
  (hc : ∀ f : Lp ℂ 2 μ, Continuous fun t => Lp.compMeasurePreserving (φ t) (hp t) f)

/-- Apply the angular decomposition to any measure-preserving frame rotation.
Only the action law at each fixed pair of angles is needed almost everywhere. -/
def ofMeasurePreserving : Action T (Lp ℂ 2 μ) := by
  let U : AddCircle T → Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    fun t => Lp.compMeasurePreservingₗᵢ ℂ (φ t) (hp t)
  have ha (t : AddCircle T) (f : Lp ℂ 2 μ) : ⇑(U t f) =ᵐ[μ] f ∘ φ t :=
    Lp.coeFn_compMeasurePreserving f (hp t)
  have h₀ (f : Lp ℂ 2 μ) : U 0 f = f := by
    apply Lp.ext
    filter_upwards [ha 0 f, hzero] with x hx hz
    rw [hx, Function.comp_apply, hz]
  have hs (s t : AddCircle T) (f : Lp ℂ 2 μ) : U (s + t) f = U s (U t f) := by
    apply Lp.ext
    filter_upwards [ha (s + t) f, ha s (U t f), (hp s).quasiMeasurePreserving.ae (ha t f),
      hadd t s] with x ha₁ ha₂ hb he
    rw [ha₁, ha₂, Function.comp_apply, Function.comp_apply, hb, Function.comp_apply,
      add_comm s t, he]
  have hsurj (t : AddCircle T) : Function.Surjective (U t) := by
    intro f
    refine ⟨U (-t) f, ?_⟩
    rw [← hs, add_neg_cancel, h₀]
  exact ⟨fun t => LinearIsometryEquiv.ofSurjective (U t) (hsurj t), h₀, hs, hc⟩

theorem ofMeasurePreserving_ae (t : AddCircle T) (f : Lp ℂ 2 μ) :
    ⇑((ofMeasurePreserving φ hp hzero hadd hc).act t f) =ᵐ[μ] f ∘ φ t :=
  Lp.coeFn_compMeasurePreserving f (hp t)

end PhaseSpace

section Regular

variable (T : ℝ) [hT : Fact (0 < T)]

/-- Translation of the angular variable on the circle with probability Haar measure. -/
def regular : Action T (Lp ℂ 2 (@haarAddCircle T hT)) := by
  refine ofMeasurePreserving (fun t x => t + x)
    (measurePreserving_add_left haarAddCircle) ?_ ?_ ?_
  · exact Eventually.of_forall fun x => zero_add x
  · exact fun s t => Eventually.of_forall fun x => add_assoc s t x
  · intro f
    let F : C(AddCircle T × AddCircle T, AddCircle T) :=
      ⟨fun p => p.1 + p.2, continuous_fst.add continuous_snd⟩
    exact (show Continuous (fun _ : AddCircle T => f) from continuous_const).compMeasurePreservingLp
      F.curry.continuous (measurePreserving_add_left haarAddCircle) (by norm_num)

theorem regular_ae (t : AddCircle T) (f : Lp ℂ 2 (@haarAddCircle T hT)) :
    ⇑((regular T).act t f) =ᵐ[haarAddCircle] fun x => f (t + x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left haarAddCircle t)

theorem regular_weight (k : ℤ) (t : AddCircle T) :
    (regular T).act t (fourierLp 2 k) = fourier k t • fourierLp 2 k := by
  apply Lp.ext
  filter_upwards [regular_ae T t (fourierLp 2 k),
    Lp.coeFn_smul (fourier k t) (@fourierLp T hT 2 _ k), coeFn_fourierLp 2 k,
    (measurePreserving_add_left (@haarAddCircle T hT) t).quasiMeasurePreserving.ae
      (coeFn_fourierLp 2 k)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃, h₄]
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul, smul_eq_mul]

/-- For the regular action these are the usual rank-one projections of
the Fourier Hilbert basis, with Mathlib's normalization and signs. -/
theorem regular_proj (j : ℤ) (f : Lp ℂ 2 (@haarAddCircle T hT)) :
    (regular T).proj j f = fourierCoeff f j • fourierLp 2 j := by
  have h := ((regular T).proj j).hasSum (hasSum_fourier_series_L2 f)
  apply h.unique
  apply (hasSum_ite_eq j (fourierCoeff f j • fourierLp 2 j)).congr_fun
  intro k
  rw [map_smul, (regular T).proj_of_weight (regular_weight T k)]
  by_cases he : j = k
  · subst k
    simp
  · simp [he, Ne.symm he]

end Regular

end Billiards.Fourier
