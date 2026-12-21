import Billiards.Koopman
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
/-!
# Measurable Hilbert-valued sections of a product set

An indicator on the product gives a single strongly measurable map into
the complex L² space. Invariance of the set yields equivariance of this
map for each time separately, allowing time-dependent exceptional sets.
-/

open MeasureTheory Filter TopologicalSpace Metric
open scoped ENNReal

noncomputable section

namespace Billiards.Sections

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {B : Set (X × X)} {φ : ℝ → X → X}

/-- Test strong measurability on all distance functions. Separability
allows a countable family of balls for each open set. -/
theorem stronglyMeasurable_of_dist {H : Type*} [MetricSpace H] [SeparableSpace H]
    {g : X → H} (hd : ∀ a, Measurable fun x => dist (g x) a) : StronglyMeasurable g := by
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  have hb : IsTopologicalBasis {s : Set H | ∃ a : H, ∃ r : ℝ, s = ball a r} := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨a, r, rfl⟩
      exact isOpen_ball
    · intro a s ha hs
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs a ha
      exact ⟨ball a r, ⟨a, r, rfl⟩, mem_ball_self hr, hsub⟩
  obtain ⟨S, hS, hcount, rfl⟩ := hb.exists_countable_biUnion_of_isOpen hU
  simp only [Set.preimage_iUnion]
  apply MeasurableSet.biUnion hcount
  intro s hs
  obtain ⟨a, r, rfl⟩ := hS hs
  exact measurableSet_lt (hd a) measurable_const

/-- Fubini for the norm of a difference against a fixed L² function.
Joint measurability is required of f, not of the chosen L² representatives. -/
theorem stronglyMeasurable_sections [SeparableSpace (Lp ℂ 2 μ)]
    {f : X × X → ℂ} (hf : Measurable f) {g : X → Lp ℂ 2 μ}
    (hg : ∀ x, ∀ᵐ y ∂μ, g x y = f (x, y)) : StronglyMeasurable g := by
  apply stronglyMeasurable_of_dist
  intro a
  let k := (2 : ℝ≥0∞).toReal
  let F : X × X → ℝ≥0∞ := fun z => ‖f z - a z.2‖ₑ ^ k
  have hF : Measurable F :=
    (hf.sub ((Lp.stronglyMeasurable a).measurable.comp measurable_snd)).enorm.pow_const k
  have he (x : X) :
      dist (g x) a = ((∫⁻ y, F (x, y) ∂μ) ^ (1 / k)).toReal := by
    rw [Lp.dist_def]
    have hdiff : (⇑(g x) - ⇑a) =ᵐ[μ] (fun y => f (x, y) - a y) :=
      (hg x).mono fun y hy => congrArg (· - a y) hy
    rw [eLpNorm_congr_ae hdiff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp_rw [he]
  exact ((hF.lintegral_prod_right' (ν := μ)).pow_const (1 / k)).ennreal_toReal

omit [MeasurableSpace X] in
/-- The section of an indicator is bounded, even on the exceptional set of base points. -/
theorem indicator_bound (B : Set (X × X)) (x y : X) :
    ‖B.indicator (fun _ => (1 : ℂ)) (x, y)‖ ≤ 1 := by
  by_cases h : (x, y) ∈ B <;> simp [h]

theorem indicator_mem (μ : Measure X) [IsProbabilityMeasure μ] (hB : MeasurableSet B) (x : X) :
    MemLp (fun y => B.indicator (fun _ => (1 : ℂ)) (x, y)) 2 μ :=
  MemLp.of_bound ((measurable_const.indicator hB).comp
    measurable_prodMk_left).aestronglyMeasurable 1 (Eventually.of_forall (indicator_bound B x))

def sections (μ : Measure X) [IsProbabilityMeasure μ] (hB : MeasurableSet B) :
    X → Lp ℂ 2 μ := fun x => (indicator_mem μ hB x).toLp _

theorem sections_apply (hB : MeasurableSet B) (x : X) :
    ∀ᵐ y ∂μ, sections μ hB x y = B.indicator (fun _ => (1 : ℂ)) (x, y) :=
  (indicator_mem μ hB x).coeFn_toLp

theorem sections_norm_le (hB : MeasurableSet B) (x : X) : ‖sections μ hB x‖ ≤ 1 := by
  have hb : ∀ᵐ y ∂μ, ‖sections μ hB x y‖ ≤ 1 :=
    (sections_apply hB x).mono fun y hy => hy.symm ▸ indicator_bound B x y
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hb

theorem sections_memLp [SeparableSpace (Lp ℂ 2 μ)] (hB : MeasurableSet B) :
    MemLp (sections μ hB) 2 μ := by
  have hm : StronglyMeasurable (sections μ hB) :=
    stronglyMeasurable_sections (f := B.indicator fun _ => (1 : ℂ))
      (measurable_const.indicator hB) (sections_apply hB)
  exact MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (sections_norm_le hB))

/-- Invariance of the product set gives backward Koopman equivariance.
Only the relation at the displayed time is required. -/
theorem sections_equivariant (D : Koopman.Dynamics μ φ) (hB : MeasurableSet B) (t : ℝ)
    (hinv : (Prod.map (φ t) (φ t)) ⁻¹' B =ᵐ[μ.prod μ] B) :
    ∀ᵐ x ∂μ, sections μ hB (φ t x) = D.pull (-t) (sections μ hB x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (eventuallyEq_set.mp hinv)] with x hx
  have he : D.pull t (sections μ hB (φ t x)) = sections μ hB x := by
    apply Lp.ext
    filter_upwards [D.pull_ae t (sections μ hB (φ t x)), sections_apply hB x,
      (D.preserve t).quasiMeasurePreserving.ae (sections_apply hB (φ t x)), hx]
      with y hy hs hφ hxy
    rw [hy, Function.comp_apply, hφ, hs]
    change (φ t x, φ t y) ∈ B ↔ (x, y) ∈ B at hxy
    by_cases hb : (x, y) ∈ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hxy.mpr hb)]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (mt hxy.mp hb)]
  rw [← he, ← D.pull_add, neg_add_cancel, D.pull_zero]

/-- Riesz-kernel input for the product ergodicity argument. -/
theorem exists_sections [SeparableSpace (Lp ℂ 2 μ)] (hB : MeasurableSet B) :
    ∃ g : X → Lp ℂ 2 μ, MemLp g 2 μ ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g x y = B.indicator (fun _ => (1 : ℂ)) (x, y) :=
  ⟨sections μ hB, sections_memLp hB, Eventually.of_forall (sections_apply hB)⟩

/-- An invariant product event gives a single equivariant section map. -/
theorem exists_equivariant_sections [SeparableSpace (Lp ℂ 2 μ)]
    (D : Koopman.Dynamics μ φ) (hB : MeasurableSet B)
    (hinv : ∀ t, (Prod.map (φ t) (φ t)) ⁻¹' B =ᵐ[μ.prod μ] B) :
    ∃ g : X → Lp ℂ 2 μ, MemLp g 2 μ ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g x y = B.indicator (fun _ => (1 : ℂ)) (x, y)) ∧
      ∀ t, ∀ᵐ x ∂μ, g (φ t x) = D.pull (-t) (g x) :=
  ⟨sections μ hB, sections_memLp hB, Eventually.of_forall (sections_apply hB),
   fun t => sections_equivariant D hB t (hinv t)⟩

end Billiards.Sections
