import Billiards.FrameChart
import Billiards.Sections
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Hilbert-valued sections of a square-integrable product function

We discard a measurable null set of base points before forming the fiber
classes. Measurability follows from the distance to each fixed L² vector,
and Fubini gives the outer square-integrability.
-/

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal

namespace Billiards.Sections

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated Y]

/-- A product L² class has a square-integrable, strongly measurable
family of L² sections agreeing on almost every fiber. -/
theorem exists_section (g : Lp ℂ 2 (μ.prod ν)) :
    ∃ h : Lp (Lp ℂ 2 ν) 2 μ, ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, h x y = g (x, y) := by
  classical
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hgood : ∀ᵐ x ∂μ, MemLp (fun y => g (x, y)) 2 ν := by
    filter_upwards [(Lp.memLp g).norm.integrable_sq.prod_right_ae,
      (Lp.memLp g).aestronglyMeasurable.prodMk_left] with x hi hm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  obtain ⟨N, hN, hmN, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let F : X × Y → ℂ := (Prod.fst ⁻¹' Nᶜ).indicator g
  have hF : Measurable F := (Lp.stronglyMeasurable g).measurable.indicator
    (measurable_fst hmN.compl)
  have hf (x : X) : MemLp (fun y => F (x, y)) 2 ν := by
    by_cases hx : x ∈ N
    · simp [F, hx]
    · have h : MemLp (fun y => g (x, y)) 2 ν := by_contra fun h => hx (hN h)
      simpa [F, hx] using h
  let G : X → Lp ℂ 2 ν := fun x => (hf x).toLp _
  have he (x : X) : ⇑(G x) =ᵐ[ν] fun y => F (x, y) := (hf x).coeFn_toLp
  have hagree : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G x y = g (x, y) := by
    have hN' : ∀ᵐ x ∂μ, x ∉ N := by simpa [ae_iff] using hzero
    filter_upwards [hN'] with x hx
    simpa [F, hx, Filter.EventuallyEq] using he x
  have hm : StronglyMeasurable G := by
    apply stronglyMeasurable_of_dist
    intro a
    let k := (2 : ℝ≥0∞).toReal
    let D : X × Y → ℝ≥0∞ := fun z => ‖F z - a z.2‖ₑ ^ k
    have hD : Measurable D :=
      (hF.sub ((Lp.stronglyMeasurable a).measurable.comp measurable_snd)).enorm.pow_const k
    have hd (x : X) :
        dist (G x) a = ((∫⁻ y, D (x, y) ∂ν) ^ (1 / k)).toReal := by
      have hdif : (⇑(G x) - ⇑a) =ᵐ[ν] fun y => F (x, y) - a y :=
        (he x).mono fun y hy => congrArg (· - a y) hy
      rw [Lp.dist_def, eLpNorm_congr_ae hdif,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp_rw [hd]
    exact ((hD.lintegral_prod_right' (ν := ν)).pow_const (1 / k)).ennreal_toReal
  have hG : MemLp G 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply (Lp.memLp g).norm.integrable_sq.integral_prod_left.congr
    filter_upwards [hagree] with x hx
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rw [real_inner_self_eq_norm_sq, hy]
  refine ⟨hG.toLp G, ?_⟩
  filter_upwards [hG.coeFn_toLp, hagree] with x hx hy
  rw [hx]
  exact hy

end Billiards.Sections
