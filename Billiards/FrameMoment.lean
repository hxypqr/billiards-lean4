import Billiards.Projection

/-!
# Conditional covariance on the Stiefel space

Fix the first column of a reference frame and complete it to an orthonormal
basis. Acting on each of the resulting transverse pairs by the same random
orthogonal transformation gives identically distributed frames with a common
velocity. Summing the transverse terms before integration gives Parseval's
identity with the velocity term removed.
-/

noncomputable section

open MeasureTheory Billiards.Polytope Billiards.Reflection
open scoped RealInnerProductSpace Billiards.Polytope

namespace Billiards.Frame

attribute [local instance] orthogonalMS orthogonalBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "S" => Metric.sphere (0 : E) 1

private theorem pull_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {u : Y → ℝ} (hu : AEStronglyMeasurable u ν) :
    (∫ x, u (p x) ∂μ) = ∫ y, u y ∂ν := by
  have hm : AEStronglyMeasurable u (μ.map p) := by rwa [hp.map_eq]
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

/-- A single random orthogonal map works simultaneously for every reference frame. -/
private theorem common_law (f : Frame E) :
    ∃ ν : Measure O, ∀ k : Frame E, MeasurePreserving (orbit k) ν (stiefel f) := by
  refine ⟨((Measure.haar : Measure O) Set.univ)⁻¹ • Measure.haar, fun k =>
    ⟨(continuous_orbit k).measurable, ?_⟩⟩
  rw [stiefel_eq f k]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem nontrivial_ambient (f : Frame E) : Nontrivial E :=
  ⟨v f, 0, fun he => by
    have h := norm_v f
    simp [he] at h⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem adapted_basis (f : Frame E) :
    ∃ (B : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (j : Fin (Module.finrank ℝ E)), B j = v f := by
  haveI := nontrivial_ambient f
  let j : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let B := stdOrthonormalBasis ℝ E
  refine ⟨B.map (mirror (B j - v f)), j, ?_⟩
  rw [OrthonormalBasis.map_apply]
  exact Submodule.reflection_sub ((B.norm_eq_one j).trans (norm_v f).symm)

private def transverse_frame {ι : Type*} [Fintype ι] (f : Frame E)
    (B : OrthonormalBasis ι ℝ E) {j i : ι} (hj : B j = v f) (hji : j ≠ i) : Frame E :=
  ⟨(v f, B i), vv f, by rw [real_inner_self_eq_norm_sq, B.norm_eq_one, one_pow],
    by rw [← hj, B.inner_eq_zero hji]⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem transverse_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ E) (j : ι) (g : O) (a b : E) (c : ℝ) :
    ∑ i ∈ Finset.univ.erase j, c * ⟪g (B i), a⟫ * ⟪g (B i), b⟫ =
      c * (⟪a, b⟫ - ⟪g (B j), a⟫ * ⟪g (B j), b⟫) := by
  have h : ∑ i, ⟪g (B i), a⟫ * ⟪g (B i), b⟫ = ⟪a, b⟫ := by
    simp_rw [real_inner_comm a]
    simpa only [OrthonormalBasis.map_apply] using (B.map g).sum_inner_mul_inner a b
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← h, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]

/-- Multiplication by either transverse linear observable preserves integrability. -/
private theorem integrable_transverse (f : Frame E) (a : E) {h : Frame E → ℝ}
    (hh : Integrable h (stiefel f)) :
    Integrable (fun k => h k * ⟪w k, a⟫) (stiefel f) := by
  have hw : Continuous (w (E := E)) := continuous_subtype_val.snd
  apply hh.mul_bdd (c := ‖a‖) (hw.inner continuous_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun k => by
    simpa only [norm_w, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (w k) a

/-- Conditional second moment in weak form, valid for every integrable
function of the first column. The dimension factor is the transverse rank. -/
theorem conditional_moment (f : Frame E) (h : S → ℝ)
    (hh : Integrable h (sphericalProbability E)) (a b : E) :
    ((Module.finrank ℝ E : ℝ) - 1) *
        (∫ k, h (first k) * ⟪w k, a⟫ * ⟪w k, b⟫ ∂stiefel f) =
      ∫ x, h x * (⟪a, b⟫ - ⟪x.val, a⟫ * ⟪x.val, b⟫) ∂sphericalProbability E := by
  obtain ⟨B, j, hj⟩ := adapted_basis f
  obtain ⟨ν, hν⟩ := common_law f
  let I := Finset.univ.erase j
  let U (k : Frame E) := h (first k) * ⟪w k, a⟫ * ⟪w k, b⟫
  let V (x : S) := h x * (⟪a, b⟫ - ⟪x.val, a⟫ * ⟪x.val, b⟫)
  let p (g : O) := first (orbit f g)
  let F (i : Fin (Module.finrank ℝ E)) (g : O) := h (p g) * ⟪g (B i), a⟫ * ⟪g (B i), b⟫
  have hU : Integrable U (stiefel f) := integrable_transverse f b
    (integrable_transverse f a ((first_preserving f).integrable_comp_of_integrable hh))
  have hV : AEStronglyMeasurable V (sphericalProbability E) := by
    apply hh.aestronglyMeasurable.mul
    exact (continuous_const.sub ((continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const))).aestronglyMeasurable
  have hp : MeasurePreserving p ν (sphericalProbability E) := (first_preserving f).comp (hν f)
  have hF (i) (hi : i ∈ I) :
      Integrable (F i) ν ∧ (∫ g, F i g ∂ν) = ∫ k, U k ∂stiefel f := by
    have hji := (Finset.mem_erase.mp hi).1.symm
    let k := transverse_frame f B hj hji
    exact ⟨(hν k).integrable_comp_of_integrable hU,
      pull_integral (hν k) hU.aestronglyMeasurable⟩
  have hsum (g : O) : ∑ i ∈ I, F i g = V (p g) := by
    have he := transverse_sum B j g a b (h (p g))
    rw [hj] at he
    exact he
  have hcard : (I.card : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    unfold I
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ Module.finrank ℝ E from j.pos), Nat.cast_one]
  calc
    _ = ∑ _i ∈ I, ∫ k, U k ∂stiefel f := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = ∑ i ∈ I, ∫ g, F i g ∂ν := Finset.sum_congr rfl fun i hi => (hF i hi).2.symm
    _ = ∫ g, ∑ i ∈ I, F i g ∂ν := (integral_finsetSum I (fun i hi => (hF i hi).1)).symm
    _ = ∫ g, V (p g) ∂ν := by simp_rw [hsum]
    _ = _ := pull_integral hp hV

/-- The conditional moment formula for bounded measurable ambient weights.
Only the bound on unit velocities is used. -/
theorem bounded_moment (f : Frame E) (h : E → ℝ) (hm : Measurable h)
    {C : ℝ} (hb : ∀ x, ‖x‖ = 1 → |h x| ≤ C) (a b : E) :
    ((Module.finrank ℝ E : ℝ) - 1) *
        (∫ k, h (v k) * ⟪w k, a⟫ * ⟪w k, b⟫ ∂stiefel f) =
      ∫ x, h x.val * (⟪a, b⟫ - ⟪x.val, a⟫ * ⟪x.val, b⟫) ∂sphericalProbability E := by
  haveI := nontrivial_ambient f
  refine conditional_moment f (fun x => h x.val) ?_ a b
  exact (integrable_const C).mono' (hm.comp measurable_subtype_coe).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hb x.val (mem_sphere_zero_iff_norm.mp x.property))

/-- Horizontal recovery on the actual frame law. A test linear in the
direction and depending only on the velocity vanishes everywhere in the
direction variable for almost every velocity if both column tests vanish. -/
theorem horizontal_zero_of_ae {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (f : Frame E) (D : S → E →ₗ[ℝ] G) (hm : MeasurableSet {x | D x = 0})
    (hX : ∀ᵐ x ∂sphericalProbability E, D x x.val = 0)
    (hY : ∀ᵐ k ∂stiefel f, D (first k) (w k) = 0) :
    ∀ᵐ x ∂sphericalProbability E, D x = 0 := by
  obtain ⟨B, j, hj⟩ := adapted_basis f
  obtain ⟨ν, hν⟩ := common_law f
  let p (g : O) := first (orbit f g)
  have hp : MeasurePreserving p ν (sphericalProbability E) := (first_preserving f).comp (hν f)
  have hall : ∀ᵐ g ∂ν, ∀ i, D (p g) (g (B i)) = 0 := by
    rw [ae_all_iff]
    intro i
    by_cases hji : j = i
    · subst i
      rw [hj]
      exact hp.quasiMeasurePreserving.ae hX
    · exact (hν (transverse_frame f B hj hji)).quasiMeasurePreserving.ae hY
  rw [← hp.map_eq, ae_map_iff hp.measurable.aemeasurable hm]
  filter_upwards [hall] with g hg
  apply (B.map g).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.map_apply]
  exact hg i

end Billiards.Frame
