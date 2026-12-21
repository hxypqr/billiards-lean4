import Billiards.Tubes
import Billiards.Regular
import Billiards.Polytope

/-!
# Tubes about the singular set of a polytope

A singular point lies on two supporting planes with distinct unit outward
normals. The existence of an interior point rules out opposite active normals,
so every such pair gives two independent equations. This supplies the dimension
input to the tube estimate, both for ambient volume and for phase probability.
-/

open MeasureTheory Metric Submodule Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace

namespace Billiards.Polytope
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ}


/-- Ordered pairs of supporting planes with independent normals when the
first normal is nonzero. -/
abbrev RidgePair (n : ι → E) := {ij : ι × ι // n ij.2 ∉ ℝ ∙ n ij.1}

/-- The intersection may be empty or have higher codimension. -/
def ridge (Ω : Set E) (n : ι → E) (c : ι → ℝ) (ij : RidgePair n) : Set E :=
  {x | x ∈ Ω ∧ ⟪n ij.val.1, x⟫ = c ij.val.1 ∧ ⟪n ij.val.2, x⟫ = c ij.val.2}

/-- Union of the transverse intersections in the closed table. -/
def skeleton (Ω : Set E) (n : ι → E) (c : ι → ℝ) : Set E :=
  ⋃ ij : RidgePair n, ridge Ω n c ij

theorem strict_of_interior (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) {v : E} (hv : v ∈ interior Ω) (i : ι) :
    ⟪n i, v⟫ < c i := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  have hx : (δ / 2) • n i + v ∈ ball v δ := by
    rw [mem_ball, dist_add_self_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), hn, mul_one]
    linarith
  rw [hΩ] at hball
  have h := hball hx i
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
    mul_one] at h
  linarith

/-- The geometric singular set is exactly the locus with two different active
unit normals. Repeated descriptions of a single facet cause no problem. -/
theorem mem_skeleton_iff (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) (hne : (interior Ω).Nonempty) {x : E} :
    x ∈ skeleton Ω n c ↔
      x ∈ Ω ∧ ∃ i j, n i ≠ n j ∧ ⟪n i, x⟫ = c i ∧ ⟪n j, x⟫ = c j := by
  constructor
  · intro hx
    obtain ⟨⟨⟨i, j⟩, hij⟩, hx, hi, hj⟩ := Set.mem_iUnion.mp hx
    exact ⟨hx, i, j, fun he => hij (he ▸ mem_span_singleton_self _), hi, hj⟩
  · rintro ⟨hx, i, j, hij, hi, hj⟩
    have h : n j ∉ ℝ ∙ n i := by
      intro hmem
      obtain ⟨a, ha⟩ := mem_span_singleton.mp hmem
      have habs := congrArg norm ha
      rw [norm_smul, Real.norm_eq_abs, hn, hn, mul_one] at habs
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with rfl | rfl
      · exact hij (by simpa using ha)
      · obtain ⟨v, hv⟩ := hne
        have hi' := strict_of_interior hΩ hn hv i
        have hj' := strict_of_interior hΩ hn hv j
        rw [← ha, real_inner_smul_left] at hj hj'
        linarith
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), h⟩, hx, hi, hj⟩

theorem ridge_bounded (hb : Bornology.IsBounded Ω) (ij : RidgePair n) :
    Bornology.IsBounded (ridge Ω n c ij) :=
  hb.subset fun _ hx => hx.1

variable [FiniteDimensional ℝ E]

/-- Differences of points on the intersection annihilate the two-dimensional
span of the normals. No coordinates for either supporting plane are needed. -/
theorem ridge_codimension (hn : ∀ i, ‖n i‖ = 1) (ij : RidgePair n) :
    ∃ (V : Submodule ℝ E) (p : E), (∀ y ∈ ridge Ω n c ij, y - p ∈ V) ∧
      Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E := by
  let U := (ℝ ∙ n ij.val.1) ⊔ (ℝ ∙ n ij.val.2)
  have hlt : (ℝ ∙ n ij.val.1) < U :=
    lt_iff_le_not_ge.mpr ⟨le_sup_left, fun h =>
      ij.property (h (mem_sup_right (mem_span_singleton_self _)))⟩
  have hdim : Module.finrank ℝ Uᗮ + 2 ≤ Module.finrank ℝ E := by
    have h := finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))] at h
    have := U.finrank_add_finrank_orthogonal
    omega
  by_cases he : (ridge Ω n c ij).Nonempty
  · obtain ⟨p, hp⟩ := he
    refine ⟨Uᗮ, p, fun y hy => ?_, hdim⟩
    unfold U
    rw [← inf_orthogonal]
    constructor
    · apply mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_right, hy.2.1, hp.2.1, sub_self]
    · apply mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_right, hy.2.2, hp.2.2, sub_self]
  · exact ⟨Uᗮ, 0, fun y hy => (he ⟨y, hy⟩).elim, hdim⟩

/-- A maximizer of squared norm belongs to the singular skeleton in dimension
at least two. Otherwise a short segment through it, perpendicular to the
active normals, would contradict the parallelogram identity. -/
theorem skeleton_nonempty [Finite ι] (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hdim : 1 < Module.finrank ℝ E) (hn : ∀ i, ‖n i‖ = 1)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (skeleton Ω n c).Nonempty := by
  have hc : IsClosed Ω := by
    rw [hΩ, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
  obtain ⟨x, hx, hmax⟩ := (isCompact_of_isClosed_isBounded hc hb).exists_isMaxOn hne
    (f := fun y => ‖y‖ ^ 2) (continuous_norm.pow 2).continuousOn
  refine ⟨x, ?_⟩
  by_contra hx'
  have hline : ∃ U : Submodule ℝ E, Module.finrank ℝ U ≤ 1 ∧
      ∀ i, ⟪n i, x⟫ = c i → n i ∈ U := by
    by_cases he : ∃ i, ⟪n i, x⟫ = c i
    · obtain ⟨i, hi⟩ := he
      refine ⟨ℝ ∙ n i, ?_, fun j hj => ?_⟩
      · exact (finrank_span_singleton (norm_ne_zero_iff.mp
          (show ‖n i‖ ≠ 0 by rw [hn]; exact one_ne_zero))).le
      · by_contra hij
        exact hx' (Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hx, hi, hj⟩)
    · exact ⟨⊥, by simp, fun i hi => (he ⟨i, hi⟩).elim⟩
  obtain ⟨U, hu, hactive⟩ := hline
  letI : Nontrivial Uᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by
    have := U.finrank_add_finrank_orthogonal
    omega)
  have hxle : ∀ i, ⟪n i, x⟫ ≤ c i := by rwa [hΩ] at hx
  let J := {i : ι // ⟪n i, x⟫ < c i}
  have hloc : (⋂ j : J, {y : E | ⟪n j.val, y⟫ < c j.val}) ∈ 𝓝 x := by
    exact Filter.iInter_mem.mpr fun j =>
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const).mem_nhds j.property
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  have hmove (u : Uᗮ) (hu : ‖u‖ < δ) : ‖x + u.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    apply hmax
    rw [hΩ]
    intro i
    rcases (hxle i).eq_or_lt with hi | hi
    · rw [inner_add_right, (U.mem_orthogonal _).mp u.property _ (hactive i hi), add_zero, hi]
    · have hy : x + u.val ∈ ball x δ := by
        rw [mem_ball, add_comm, dist_add_self_left, Submodule.norm_coe]
        exact hu
      exact (show ⟪n i, x + u.val⟫ < c i from Set.mem_iInter.mp (hball hy) ⟨i, hi⟩).le
  obtain ⟨u, hu⟩ := exists_norm_eq Uᗮ (half_pos hδ).le
  have hu' : ‖u‖ < δ := by linarith
  have hp := hmove u hu'
  have hm := hmove (-u) (by rwa [norm_neg])
  rw [Submodule.coe_neg, ← sub_eq_add_neg] at hm
  have hpq := parallelogram_law_with_norm ℝ x u.val
  rw [Submodule.norm_coe] at hpq
  linarith [sq_pos_of_pos (show 0 < ‖u‖ by linarith)]

variable [Finite ι] [MeasurableSpace E] [BorelSpace E]

/-- The ambient volume bound includes the whole tube beyond the table. -/
theorem volume_skeleton_tube (c : ι → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      volume (cthickening h (skeleton Ω n c)) ≤ ENNReal.ofReal (C * h ^ 2) :=
  Tubes.quadratic_skeleton (ridge Ω n c) (ridge_bounded hb) (ridge_codimension hn)

/-- The tube hypothesis for a local flow on a folded space. The position law
may have a bounded density, and the radius may dominate the Euclidean distance. -/
theorem folded_skeleton_tubes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hn : ∀ i, ‖n i‖ = 1) (hb : Bornology.IsBounded Ω)
    (hs : (skeleton Ω n c).Nonempty) {p : X → E} (hp : Measurable p)
    {K : ℝ} (hK : 0 < K) (hμ : μ.map p ≤ ENNReal.ofReal K • volume)
    {r : X → ℝ} (hr : ∀ᵐ x ∂μ, infDist (p x) (skeleton Ω n c) ≤ r x) :
    ∃ C, Regular.QuadraticTubes μ r C := by
  obtain ⟨C, hC, hbound⟩ := Tubes.quadratic_folded (ridge Ω n c)
    (ridge_bounded hb) (ridge_codimension hn) hs hp hK hμ hr
  exact ⟨C, Regular.quadratic_of_bound hC.le zero_lt_one hbound⟩

/-- The position marginal of Liouville probability on the physical phase
space has density at most the reciprocal of the table's interior volume. -/
theorem phase_position_map [Nontrivial E] (Ω : Set E) :
    (phaseProbability Ω).map (fun z => z.1.val) =
      (volume (interior Ω))⁻¹ • (volume : Measure E).restrict (interior Ω) := by
  have hmp : MeasurePreserving Subtype.val (positionProbability Ω)
      ((volume (interior Ω))⁻¹ • (volume : Measure E).restrict (interior Ω)) :=
    (measurePreserving_subtype_coe isOpen_interior.measurableSet).smul_measure _
  exact (hmp.comp (measurePreserving_fst (ν := sphericalProbability E))).map_eq

/-- On the normalized physical phase space no density or chart estimates
are assumed. The radius is the actual Euclidean distance to the skeleton. -/
theorem phase_skeleton_tubes (hdim : 1 < Module.rank ℝ E) (hn : ∀ i, ‖n i‖ = 1)
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) :
    ∃ C, Regular.QuadraticTubes (phaseProbability Ω)
      (fun z => infDist z.1.val (skeleton Ω n c)) C := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  have hd : 1 < Module.finrank ℝ E := by
    rw [← Module.finrank_eq_rank] at hdim
    exact_mod_cast hdim
  have hs := skeleton_nonempty hΩ hd hn hb (hne.mono interior_subset)
  let a := (volume (interior Ω))⁻¹
  have ha : a ≠ ∞ := ENNReal.inv_ne_top.mpr (isOpen_interior.measure_ne_zero volume hne)
  have ha₀ : a ≠ 0 := ENNReal.inv_ne_zero.mpr (hb.subset interior_subset).measure_lt_top.ne
  have hμ : (phaseProbability Ω).map (fun z => z.1.val) ≤
      ENNReal.ofReal a.toReal • (volume : Measure E) := by
    rw [phase_position_map, ENNReal.ofReal_toReal ha]
    intro A
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
  exact folded_skeleton_tubes hn hb hs (measurable_subtype_coe.comp measurable_fst)
    (ENNReal.toReal_pos ha₀ ha) hμ (Eventually.of_forall fun _ => le_rfl)

end
end Billiards.Polytope
