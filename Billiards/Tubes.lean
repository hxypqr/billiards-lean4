import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Tubes around a polyhedral skeleton

Orthogonal projection and the product formula for Lebesgue measure give a
tube estimate with the true codimension exponent. The closed tube uses
distance to a set, so the faces need not be closed or measurable.
-/

open MeasureTheory Metric Submodule
open scoped ENNReal

namespace Billiards.Tubes

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal splitting preserves volume, with ordinary product measure as target. -/
theorem measurePreserving_split (V : Submodule ℝ E) :
    MeasurePreserving (fun x : E =>
      (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x)) volume
      (volume.prod volume) := by
  have h := (WithLp.volume_preserving_ofLp V Vᗮ).comp
    (LinearIsometryEquiv.measurePreserving V.orthogonalDecomposition)
  simpa only [Function.comp_def, orthogonalDecomposition_apply, WithLp.ofLp_toLp,
    Measure.volume_eq_prod] using h

omit [MeasurableSpace E] [BorelSpace E] in
/-- A tube is contained in a cylinder with fixed tangential radius and
normal radius exactly equal to the thickness. -/
theorem tube_subset_cylinder {s : Set E} {V : Submodule ℝ E} {p : E} {R h : ℝ}
    (hr : s ⊆ closedBall 0 R) (hp : ∀ y ∈ s, y - p ∈ V) (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    cthickening h s ⊆ (fun x : E =>
      (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x)) ⁻¹'
      (closedBall 0 (R + 1) ×ˢ closedBall (Vᗮ.orthogonalProjectionOnto p) h) := by
  have hp' : closure s ⊆ {y | Vᗮ.orthogonalProjectionOnto y =
      Vᗮ.orthogonalProjectionOnto p} := by
    apply closure_minimal _ (isClosed_eq Vᗮ.orthogonalProjectionOnto.continuous continuous_const)
    intro y hy
    exact sub_eq_zero.mp ((map_sub _ y p).symm.trans
      (orthogonalProjectionOnto_orthogonal_apply_eq_zero (hp y hy)))
  rw [cthickening_eq_biUnion_closedBall s h₀]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  have hdist := mem_closedBall.mp hxy
  have hyR := mem_closedBall.mp ((closure_minimal hr isClosed_closedBall) hy)
  have hpr : Vᗮ.orthogonalProjectionOnto y = Vᗮ.orthogonalProjectionOnto p := hp' hy
  constructor
  · change V.orthogonalProjectionOnto x ∈ closedBall 0 (R + 1)
    rw [mem_closedBall, dist_zero_right]
    apply (V.norm_orthogonalProjectionOnto_apply_le x).trans
    rw [← dist_zero_right]
    linarith only [dist_triangle x y 0, hyR, hdist, h₁]
  · change Vᗮ.orthogonalProjectionOnto x ∈ closedBall (Vᗮ.orthogonalProjectionOnto p) h
    rw [mem_closedBall, ← hpr, dist_eq_norm_sub, ← map_sub]
    exact (Vᗮ.norm_orthogonalProjectionOnto_apply_le _).trans
      ((dist_eq_norm_sub x y).symm.le.trans hdist)

/-- The Euclidean tube bound with the codimension exponent. -/
theorem volume_tube {s : Set E} {V : Submodule ℝ E} {p : E} {R h : ℝ}
    (hr : s ⊆ closedBall 0 R) (hp : ∀ y ∈ s, y - p ∈ V) (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    volume (cthickening h s) ≤ volume (closedBall (0 : V) (R + 1)) *
      (ENNReal.ofReal (h ^ Module.finrank ℝ Vᗮ) * volume (ball (0 : Vᗮ) 1)) := by
  refine (measure_mono (tube_subset_cylinder hr hp h₀ h₁)).trans ?_
  rw [(measurePreserving_split V).measure_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.prod_prod, Measure.addHaar_closedBall volume _ h₀]

/-- Any bounded subset of an affine flat of codimension at least two has
a quadratic tube bound, uniformly on the entire range of thicknesses from zero to one. -/
theorem quadratic_of_bounded {s : Set E} {V : Submodule ℝ E} {p : E}
    (hb : Bornology.IsBounded s) (hp : ∀ y ∈ s, y - p ∈ V)
    (hd : Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      volume (cthickening h s) ≤ ENNReal.ofReal (C * h ^ 2) := by
  obtain ⟨R, hr⟩ := hb.subset_closedBall 0
  let a := volume (closedBall (0 : V) (R + 1))
  let b := volume (ball (0 : Vᗮ) 1)
  have ha : a ≠ ∞ := measure_closedBall_lt_top.ne
  have hb' : b ≠ ∞ := measure_ball_lt_top.ne
  have hcodim : 2 ≤ Module.finrank ℝ Vᗮ := by
    have := V.finrank_add_finrank_orthogonal
    omega
  refine ⟨a.toReal * b.toReal, by positivity, fun h h₀ h₁ => ?_⟩
  refine (volume_tube hr hp h₀ h₁).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb']
  rw [mul_assoc, mul_comm b]
  exact mul_le_mul_right (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one h₀ h₁ hcodim)) _) _

section Family

variable {X : Type*} [MetricSpace X] [ProperSpace X] {ι : Type*} [Finite ι]

/-- Closed tubes about a finite union split into the union of the closed tubes. -/
theorem cthickening_family (s : ι → Set X) {h : ℝ} (h₀ : 0 ≤ h) :
    cthickening h (⋃ i, s i) = ⋃ i, cthickening h (s i) := by
  simp only [cthickening_eq_biUnion_closedBall _ h₀, closure_iUnion_of_finite]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨y, ⟨i, hi⟩, hxy⟩
    exact ⟨i, y, hi, hxy⟩
  · rintro ⟨i, y, hi, hxy⟩
    exact ⟨y, ⟨i, hi⟩, hxy⟩

/-- The same estimate survives a finite union. Empty families are allowed. -/
theorem quadratic_union [MeasurableSpace X] {μ : Measure X} {s : ι → Set X}
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      μ (cthickening r (s i)) ≤ ENNReal.ofReal (C * r ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      μ (cthickening r (⋃ i, s i)) ≤ ENNReal.ofReal (C * r ^ 2) := by
  letI := Fintype.ofFinite ι
  choose C hC hbound using h
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨(∑ i, C i) + 1, by positivity, fun r hr hr' => ?_⟩
  rw [cthickening_family _ hr]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hbound i r hr hr').trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (sq_nonneg r)),
    ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    zero_le_one) (sq_nonneg _))

end Family

/-- The codimension-two skeleton estimate in the polytope paper. Each face may
live in a different affine flat and the family may contain lower-dimensional faces. -/
theorem quadratic_skeleton {ι : Type*} [Finite ι] (s : ι → Set E)
    (hb : ∀ i, Bornology.IsBounded (s i))
    (hd : ∀ i, ∃ (V : Submodule ℝ E) (p : E),
      (∀ y ∈ s i, y - p ∈ V) ∧ Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      volume (cthickening h (⋃ i, s i)) ≤ ENNReal.ofReal (C * h ^ 2) := by
  apply quadratic_union
  intro i
  obtain ⟨V, p, hp, hdim⟩ := hd i
  exact quadratic_of_bounded (hb i) hp hdim

/-- Transfer the estimate to a folded table or its phase space. Folding
being distance nonincreasing only needs to give the indicated inequality.
The constant K can include both copies and the normalization of volume. -/
theorem quadratic_folded {X ι : Type*} [MeasurableSpace X] [Finite ι] {μ : Measure X}
    (s : ι → Set E) (hb : ∀ i, Bornology.IsBounded (s i))
    (hd : ∀ i, ∃ (V : Submodule ℝ E) (p : E),
      (∀ y ∈ s i, y - p ∈ V) ∧ Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E)
    (hne : (⋃ i, s i).Nonempty) {p : X → E} (hp : Measurable p)
    {K : ℝ} (hK : 0 < K) (hμ : μ.map p ≤ ENNReal.ofReal K • volume)
    {r : X → ℝ} (hr : ∀ᵐ x ∂μ, infDist (p x) (⋃ i, s i) ≤ r x) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      μ {x | r x ≤ h} ≤ ENNReal.ofReal (C * h ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := quadratic_skeleton s hb hd
  refine ⟨K * C, mul_pos hK hC, fun h h₀ h₁ => ?_⟩
  let A := cthickening h (⋃ i, s i)
  have hA : MeasurableSet A := isClosed_cthickening.measurableSet
  calc
    _ ≤ μ (p ⁻¹' A) := by
      apply measure_mono_ae
      exact hr.mono fun x hx hxr => mem_cthickening_iff.mpr
        ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) h₀).mpr (hx.trans hxr))
    _ = μ.map p A := (Measure.map_apply hp hA).symm
    _ ≤ (ENNReal.ofReal K • volume) A := hμ A
    _ ≤ _ := by
      rw [Measure.smul_apply, smul_eq_mul, mul_assoc K, ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_right (hbound _ h₀ h₁) _

/-- In polar coordinates (angle, radius), the area element of the metric cone
of angle β is r dθ dr. Restricting to positive radius omits the null apex. -/
def coneArea (β : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 β)).prod
    ((volume.withDensity ENNReal.ofReal).restrict (Set.Ioi 0))

theorem cone_disk_area {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    coneArea β {z | z.2 ≤ h} = ENNReal.ofReal (β / 2 * h ^ 2) := by
  have hi : Integrable (fun t : ℝ => t) (volume.restrict (Set.Ioc 0 h)) :=
    continuous_id.integrableOn_Ioc
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 h)] (fun t : ℝ => t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1.le
  rw [show {z : ℝ × ℝ | z.2 ≤ h} = Set.univ ×ˢ Set.Iic h by ext; simp, coneArea,
    Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi,
    withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi hpos,
    ← intervalIntegral.integral_of_le hh, integral_id, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul hβ]
  congr 1
  ring

/-- Finite families of polar charts dominating a neighborhood of the tips.
Chart overlaps and the singular apex require no disjointness argument. -/
theorem cone_tube {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    {r : X → ℝ} (hr : Measurable r) {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    {φ : ι → ℝ × ℝ → X} (hφ : ∀ i, Measurable (φ i))
    {R : ℝ} (hrad : ∀ i, ∀ᵐ z ∂(coneArea (β i)).restrict {z | z.2 ≤ R}, r (φ i z) = z.2)
    (hcov : μ.restrict {x | r x ≤ R} ≤
      Measure.sum fun i => ((coneArea (β i)).restrict {z | z.2 ≤ R}).map (φ i))
    {h : ℝ} (h₀ : 0 ≤ h) (hR : h ≤ R) :
    μ {x | r x ≤ h} ≤ ENNReal.ofReal ((∑ i, β i / 2) * h ^ 2) := by
  let A := {x | r x ≤ h}
  have hA : MeasurableSet A := measurableSet_le hr measurable_const
  have hsub : A ⊆ {x | r x ≤ R} := fun _ hx => le_trans hx hR
  calc
    _ = μ.restrict {x | r x ≤ R} A := by
      rw [Measure.restrict_apply hA, Set.inter_eq_self_of_subset_left hsub]
    _ ≤ (Measure.sum fun i => ((coneArea (β i)).restrict {z | z.2 ≤ R}).map (φ i)) A := hcov A
    _ ≤ _ := by
      rw [Measure.sum_apply _ hA, tsum_fintype, Finset.sum_mul,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (div_nonneg (hβ i) zero_le_two) (sq_nonneg h))]
      apply Finset.sum_le_sum
      intro i _
      rw [Measure.map_apply (hφ i) hA, ← cone_disk_area (hβ i) h₀]
      refine le_trans (measure_mono_ae ?_) (Measure.restrict_apply_le _ _)
      exact (hrad i).mono fun z hz ha => (show z.2 ≤ h from hz ▸
        (show r (φ i z) ≤ h from ha))

/-- Passing to the product with a probability distribution of directions
does not enlarge a tube. This also accounts for a constant base normalization. -/
theorem phase_tube {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {r : X → ℝ} (hr : Measurable r) {h C : ℝ}
    (ht : μ {x | r x ≤ h} ≤ ENNReal.ofReal (C * h ^ 2))
    {a : ℝ} (ha : 0 ≤ a) :
    ((ENNReal.ofReal a • μ).prod ν) {z | r z.1 ≤ h} ≤
      ENNReal.ofReal (a * C * h ^ 2) := by
  have hA : MeasurableSet {x | r x ≤ h} := measurableSet_le hr measurable_const
  change ((ENNReal.ofReal a • μ).prod ν) (Prod.fst ⁻¹' {x | r x ≤ h}) ≤ _
  rw [measurePreserving_fst.measure_preimage hA.nullMeasurableSet,
    Measure.smul_apply, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul ha]
  exact mul_le_mul_right ht _

/-- A concrete phase-space estimate over a bounded polytope, with arbitrary
restriction to the configuration domain and any probability law of directions. -/
theorem phase_skeleton {ι Y : Type*} [Finite ι] [MeasurableSpace Y]
    (s : ι → Set E) (hb : ∀ i, Bornology.IsBounded (s i))
    (hd : ∀ i, ∃ (V : Submodule ℝ E) (p : E),
      (∀ y ∈ s i, y - p ∈ V) ∧ Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E)
    (hne : (⋃ i, s i).Nonempty) (Ω : Set E) (ν : Measure Y) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ((ENNReal.ofReal a • volume.restrict Ω).prod ν)
        {z | infDist z.1 (⋃ i, s i) ≤ h} ≤ ENNReal.ofReal (C * h ^ 2) := by
  obtain ⟨C, hC, ht⟩ := quadratic_skeleton s hb hd
  refine ⟨a * C, mul_pos ha hC, fun h h₀ h₁ => ?_⟩
  refine phase_tube (continuous_infDist_pt _).measurable ?_ ha.le
  refine (Measure.restrict_apply_le Ω _).trans ?_
  have he : {x | infDist x (⋃ i, s i) ≤ h} = cthickening h (⋃ i, s i) := by
    ext x
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) h₀).symm.trans
      mem_cthickening_iff.symm
  rw [he]
  exact ht _ h₀ h₁

end

end Billiards.Tubes

