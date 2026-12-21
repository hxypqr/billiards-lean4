import Billiards.Averages
import Billiards.Grid
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Exponential

/-!
# From the grid estimate to cutoff vectors for the twisted flow

The forbidden-tube operator is multiplication by an indicator on L².
We express the twisted backward evolution at the transported point.
-/

noncomputable section

namespace Billiards.Cutoff

open Filter Topology MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {φ : ℝ → X → X} {r : X → ℝ} {L ε T C ω : ℝ}

private def restrictVector (μ : Measure X) {B : Set X} (hB : MeasurableSet B)
    (F : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp F).indicator hB).toLp _

private theorem restrictVector_ae {B : Set X} (hB : MeasurableSet B) (F : Lp ℂ 2 μ) :
    ⇑(restrictVector μ hB F) =ᵐ[μ] B.indicator F :=
  ((Lp.memLp F).indicator hB).coeFn_toLp

/-- Real-linear multiplication by the indicator of a measurable set. -/
def restrictCLM (μ : Measure X) {B : Set X} (hB : MeasurableSet B) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := restrictVector μ hB
       map_add' := by
         intro F G
         apply Lp.ext
         filter_upwards [restrictVector_ae hB (F + G), Lp.coeFn_add F G,
           Lp.coeFn_add (restrictVector μ hB F) (restrictVector μ hB G),
           restrictVector_ae hB F, restrictVector_ae hB G] with x h₁ h₂ h₃ h₄ h₅
         rw [h₁, h₃, Pi.add_apply, h₄, h₅]
         by_cases hx : x ∈ B
         · simp only [Set.indicator_of_mem hx, h₂, Pi.add_apply]
         · simp only [Set.indicator_of_notMem hx, add_zero]
       map_smul' := by
         intro c F
         change restrictVector μ hB (c • F) = c • restrictVector μ hB F
         apply Lp.ext
         filter_upwards [restrictVector_ae hB (c • F), Lp.coeFn_smul c F,
           Lp.coeFn_smul c (restrictVector μ hB F), restrictVector_ae hB F] with x h₁ h₂ h₃ h₄
         rw [h₁, h₃, Pi.smul_apply, h₄]
         by_cases hx : x ∈ B
         · simp only [Set.indicator_of_mem hx, h₂, Pi.smul_apply]
         · simp only [Set.indicator_of_notMem hx, smul_zero] } : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ)
    1 (by
      intro F
      change ‖restrictVector μ hB F‖ ≤ 1 * ‖F‖
      unfold restrictVector
      rw [one_mul, Lp.norm_toLp, Lp.norm_def F]
      exact ENNReal.toReal_mono (Lp.memLp F).eLpNorm_lt_top.ne (eLpNorm_indicator_le _))

/-- Projection onto the forbidden tube at scale ε. -/
def projection (μ : Measure X) (hr : Measurable r) (L ε : ℝ) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  restrictCLM μ (B := {x | r x ≤ L * ε}) (measurableSet_le hr measurable_const)

theorem projection_ae (hr : Measurable r) (F : Lp ℂ 2 μ) :
    ⇑(projection μ hr L ε F) =ᵐ[μ] {x | r x ≤ L * ε}.indicator F :=
  restrictVector_ae (measurableSet_le hr measurable_const) F

/-- The Koopman action in the sign convention of the two time averages.
For each fixed t the exceptional null set may depend on the input and t. -/
def Twisted (A : Averages.Flow (Lp ℂ 2 μ)) (φ : ℝ → X → X) (ω : ℝ) : Prop :=
  ∀ (t : ℝ) (a : Lp ℂ 2 μ), ∀ᵐ x ∂μ,
    A.op t a (φ t x) = Complex.exp (Complex.I * ω * t) * a x

variable (A : Averages.Flow (Lp ℂ 2 μ))

/-- A supported cutoff vector stays outside the forbidden tube under evolution
for each fixed time in the averaging interval. -/
theorem transported_support (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hact : Twisted A φ ω) {a : Lp ℂ 2 μ}
    (hgood : ∀ᵐ x ∂μ, a x ≠ 0 → ∀ u ∈ Set.Icc 0 T, L * ε < r (φ u x))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    projection μ hr L ε (A.op t a) = 0 := by
  let H := projection μ hr L ε (A.op t a)
  have hzero : ∀ᵐ y ∂Measure.map (φ t) μ, H y = 0 := by
    apply (ae_map_iff (hp t).measurable.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable H).measurable measurable_const)).mpr
    have hproj := (hp t).quasiMeasurePreserving.ae
      (projection_ae (L := L) (ε := ε) hr (A.op t a))
    filter_upwards [hproj, hgood, hact t a] with x hx hg ha
    change projection μ hr L ε (A.op t a) (φ t x) = 0
    rw [hx]
    by_cases h : φ t x ∈ {y | r y ≤ L * ε}
    · have hz : a x = 0 := by
        by_contra hne
        exact (not_lt_of_ge h) (hg hne t ht)
      rw [Set.indicator_of_mem h, ha, hz, mul_zero]
    · exact Set.indicator_of_notMem h _
  rw [(hp t).map_eq] at hzero
  apply Lp.ext
  exact (show ⇑H =ᵐ[μ] 0 from hzero).trans (Lp.coeFn_zero ℂ 2 μ).symm

/-- Nested scales from the grid argument supply the cutoff hypothesis for
the abstract time-average theorem. -/
theorem cutoffs (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hact : Twisted A φ ω)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C)
    (htube : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    (F : Lp ℂ 2 μ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Averages.Cutoffs A (projection μ hr L) F s
      (Grid.massModulus μ F (ENNReal.ofReal (2 * C * s))).toReal := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with s hs hs1
  unfold Averages.Cutoffs
  filter_upwards [eventually_mem_nhdsWithin, htube,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < s from hs))] with ε hε ht he
  obtain ⟨a, ha, herr, hgood⟩ := Grid.exists_cutoff_Lp hp hr hlip hC hε he hs1 ht F
  exact ⟨a, ha, herr, transported_support A hp hr hact hgood⟩

/-- Apply the grid cutoff and orbit averages to a fixed vector of the twisted
evolution. The remaining analytic input identifies critical weak limits. -/
theorem mem_of_critical [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r) (hact : Twisted A φ ω)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C)
    (htube : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    {S : Set (Lp ℂ 2 μ)} (hS : IsClosed S)
    (hrig : Averages.CriticalRigidity A (projection μ hr L) S)
    {F : Lp ℂ 2 μ} (hF : ∀ t, A.op t F = F) :
    F ∈ S :=
  Averages.mem_of_cutoffs A (projection μ hr L) hS hrig hF
    ((Grid.scaled_modulus_toReal_tendsto F C).mono_left nhdsWithin_le_nhds)
    (cutoffs A hp hr hact hlip hC htube F)

end Billiards.Cutoff
