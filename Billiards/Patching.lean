import Billiards.Exchange
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Local checks for the spatial operators

At the larger of the two scales, cover the allowed region by countably
many chart cores. For an input in a core, propagate its support twice.
For a test in a core, read the two operations on successively smaller balls.
Both arguments use only single-step coordinate formulas. Overlaps need no
multiplicity bound, and there is no summation of chartwise operator norms.
-/

noncomputable section
open MeasureTheory Measure Filter Function
open scoped InnerProductSpace
namespace Billiards.Patching

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Countable ι]

/-- Essential support containment, without a topology on the global space. -/
def Inside (u : Lp ℂ 2 μ) (A : Set X) : Prop := ∀ᵐ x ∂μ, u x ≠ 0 → x ∈ A

def Agree (u v : Lp ℂ 2 μ) (A : Set X) : Prop := ∀ᵐ x ∂μ, x ∈ A → u x = v x

theorem Inside.mono {u : Lp ℂ 2 μ} {A B : Set X} (h : Inside u A) (hs : A ⊆ B) :
    Inside u B := Eventually.mono h fun _ hx hne => hs (hx hne)

theorem Agree.inner {u v w : Lp ℂ 2 μ} {A : Set X} (h : Agree u v A) (hw : Inside w A) :
    ⟪u, w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h, hw] with x hx hx'
  by_cases he : w x = 0
  · simp only [he, inner_zero_right]
  · rw [hx (hx' he)]

theorem Agree.eq {u v : Lp ℂ 2 μ} {A : Set X} (h : Agree u v A)
    (hu : Inside u A) (hv : Inside v A) : u = v := by
  apply Lp.ext
  filter_upwards [h, hu, hv] with x hx h₁ h₂
  by_cases he : x ∈ A
  · exact hx he
  · exact (not_not.mp (mt h₁ he)).trans (not_not.mp (mt h₂ he)).symm

/-- Countably many possibly overlapping sets suffice for testing an inner
product. On each patch, test against the restricted difference itself. -/
theorem inner_of_cover {A : ι → Set X} (hm : ∀ i, MeasurableSet (A i))
    {w : Lp ℂ 2 μ} (hw : ∀ᵐ x ∂μ, w x ≠ 0 → ∃ i, x ∈ A i)
    {u v : Lp ℂ 2 μ}
    (h : ∀ i, ∀ f : Lp ℂ 2 μ, Inside f (A i) → ⟪u, f⟫_ℂ = ⟪v, f⟫_ℂ) :
    ⟪u, w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have hall : ∀ᵐ x ∂μ, ∀ i, x ∈ A i → (u - v) x = 0 := by
    apply ae_all_iff.mpr
    intro i
    let f := ((Lp.memLp (u - v)).indicator (hm i)).toLp _
    have he : ⇑f =ᵐ[μ] (A i).indicator (u - v : Lp ℂ 2 μ) :=
      ((Lp.memLp (u - v)).indicator (hm i)).coeFn_toLp
    have hf : Inside f (A i) := by
      filter_upwards [he] with x hx hn
      by_contra ho
      exact hn (hx.trans (Set.indicator_of_notMem ho _))
    have ha : Agree f (u - v) (A i) := he.mono fun _ hx hy => hx.trans (Set.indicator_of_mem hy _)
    have hz : f = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [ha.inner hf, inner_sub_left, h i f hf, sub_self]
    rw [hz] at he
    filter_upwards [he, Lp.coeFn_zero ℂ 2 μ] with x hx hx' hy
    rw [Set.indicator_of_mem hy, hx'] at hx
    exact hx.symm
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hall, hw, Lp.coeFn_sub u v] with x hx hx' he
  by_cases hz : w x = 0
  · simp only [hz, inner_zero_right]
  obtain ⟨i, hi⟩ := hx' hz
  have heq := hx i hi
  rw [he, Pi.sub_apply, sub_eq_zero] at heq
  rw [heq]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ν : Measure E}

/-- A chart measures spatial distance from its center by `size`. Auxiliary
coordinates may be present in the global space. The parametrization need
only push forward the restricted measure. -/
structure Chart (μ : Measure X) (ν : Measure E) (R : ℝ) where
  size : X → ℝ
  measurable : Measurable size
  center : E
  domain : Set E
  domain_meas : MeasurableSet domain
  buffer : Metric.ball center (4 * R) ⊆ domain
  place : E → X
  preserve : MeasurePreserving place (ν.restrict domain) (μ.restrict {x | size x < 4 * R})
  radial : ∀ᵐ y ∂ν.restrict domain, size (place y) = dist y center

namespace Chart

variable {R : ℝ} (C : Chart μ ν R)

def zone (a : ℝ) := {x | C.size x < a}

theorem measurable_zone (a : ℝ) : MeasurableSet (C.zone a) :=
  measurableSet_lt C.measurable measurable_const

private theorem mem (f : Lp ℂ 2 μ) : MemLp (C.domain.indicator (f ∘ C.place)) 2 ν :=
  (memLp_indicator_iff_restrict C.domain_meas).mpr
    (((Lp.memLp f).mono_measure Measure.restrict_le_self).comp_measurePreserving C.preserve)

/-- Actual L² restriction in the chart, extended by zero. -/
def read (f : Lp ℂ 2 μ) : Lp ℂ 2 ν := (C.mem f).toLp _

theorem read_ae (f : Lp ℂ 2 μ) :
    ⇑(C.read f) =ᵐ[ν] C.domain.indicator (f ∘ C.place) := (C.mem f).coeFn_toLp

theorem read_inside {f : Lp ℂ 2 μ} {a : ℝ} (hf : Inside f (C.zone a)) :
    Inside (C.read f) (Metric.ball C.center a) := by
  have hs := C.preserve.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (s := {x | C.size x < 4 * R}) hf)
  filter_upwards [C.read_ae f, (ae_restrict_iff' C.domain_meas).mp hs,
    (ae_restrict_iff' C.domain_meas).mp C.radial] with y hy h hdist hn
  by_cases he : y ∈ C.domain
  · rw [hy, Set.indicator_of_mem he, comp_apply] at hn
    rw [Metric.mem_ball, ← hdist he]
    exact h he hn
  · exact (hn (hy.trans (Set.indicator_of_notMem he _))).elim

/-- Exact pairing when the test is supported in the chart. -/
theorem read_inner (f g : Lp ℂ 2 μ) (hg : Inside g (C.zone (4 * R))) :
    ⟪C.read f, C.read g⟫_ℂ = ⟪f, g⟫_ℂ := by
  let k := fun x => ⟪f x, g x⟫_ℂ
  have hm : AEStronglyMeasurable k ((ν.restrict C.domain).map C.place) := by
    rw [C.preserve.map_eq]
    exact (L2.integrable_inner (𝕜 := ℂ) f g).aestronglyMeasurable.restrict
  calc
    _ = ∫ y, C.domain.indicator (k ∘ C.place) y ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [C.read_ae f, C.read_ae g] with y hf hg'
      rw [hf, hg']
      by_cases hy : y ∈ C.domain
      · simp only [Set.indicator_of_mem hy, k, comp_apply]
      · simp only [Set.indicator_of_notMem hy, inner_zero_right]
    _ = ∫ x, (C.zone (4 * R)).indicator k x ∂μ := by
      rw [integral_indicator C.domain_meas, integral_indicator (C.measurable_zone _)]
      exact (integral_map C.preserve.measurable.aemeasurable hm).symm.trans
        (by rw [C.preserve.map_eq]; rfl)
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      by_cases h : x ∈ C.zone (4 * R)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, not_not.mp (mt hx h), inner_zero_right]

theorem zone_mono {a b : ℝ} (h : a ≤ b) : C.zone a ⊆ C.zone b := fun _ hx =>
  lt_of_lt_of_le hx h

theorem read_eq {f g : Lp ℂ 2 μ} {a : ℝ} (ha : a ≤ 4 * R)
    (hf : Inside f (C.zone a)) (hg : Inside g (C.zone a))
    (he : Agree (C.read f) (C.read g) (Metric.ball C.center a)) : f = g := by
  have h := he.eq (C.read_inside hf) (C.read_inside hg)
  apply ext_inner_left ℂ
  intro w
  rw [← C.read_inner w f (hf.mono (C.zone_mono ha)),
    ← C.read_inner w g (hg.mono (C.zone_mono ha)), h]

theorem norm_read_sq (f : Lp ℂ 2 μ) :
    ‖C.read f‖ ^ 2 = ∫ x in C.zone (4 * R), ‖f x‖ ^ 2 ∂μ := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2)
      ((ν.restrict C.domain).map C.place) := by
    rw [C.preserve.map_eq]
    exact (Lp.memLp f).norm.integrable_sq.aestronglyMeasurable.restrict
  calc
    _ = ∫ y, C.domain.indicator (fun z => ‖f (C.place z)‖ ^ 2) y ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [C.read_ae f] with y hy
      rw [real_inner_self_eq_norm_sq, hy]
      by_cases h : y ∈ C.domain
      · simp only [Set.indicator_of_mem h, comp_apply]
      · simp only [Set.indicator_of_notMem h, norm_zero, sq, mul_zero]
    _ = _ := by
      rw [integral_indicator C.domain_meas]
      exact (integral_map C.preserve.measurable.aemeasurable hm).symm.trans
        (by rw [C.preserve.map_eq]; rfl)

theorem norm_read (f : Lp ℂ 2 μ) : ‖C.read f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [C.norm_read_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => sq_nonneg _) (Lp.memLp f).norm.integrable_sq

/-- The chart restriction is a complex-linear contraction. -/
def restriction : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    ({ toFun := C.read
       map_add' := by
         intro f g
         have h := C.preserve.quasiMeasurePreserving.ae
           (ae_restrict_of_ae (s := {x | C.size x < 4 * R}) (Lp.coeFn_add f g))
         apply Lp.ext
         filter_upwards [C.read_ae (f + g), Lp.coeFn_add (C.read f) (C.read g),
           C.read_ae f, C.read_ae g, (ae_restrict_iff' C.domain_meas).mp h]
           with y hs ha hf hg he
         rw [hs, ha, Pi.add_apply, hf, hg]
         by_cases hy : y ∈ C.domain
         · simp only [Set.indicator_of_mem hy, comp_apply, he hy, Pi.add_apply]
         · simp only [Set.indicator_of_notMem hy, add_zero]
       map_smul' := by
         intro c f
         change C.read (c • f) = c • C.read f
         have h := C.preserve.quasiMeasurePreserving.ae
           (ae_restrict_of_ae (s := {x | C.size x < 4 * R}) (Lp.coeFn_smul c f))
         apply Lp.ext
         filter_upwards [C.read_ae (c • f), Lp.coeFn_smul c (C.read f),
           C.read_ae f, (ae_restrict_iff' C.domain_meas).mp h] with y hs ha hf he
         rw [hs, ha, Pi.smul_apply, hf]
         by_cases hy : y ∈ C.domain
         · simp only [Set.indicator_of_mem hy, comp_apply, he hy, Pi.smul_apply]
         · simp only [Set.indicator_of_notMem hy, smul_zero] } : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν)
    1 fun f => by rw [one_mul]; exact C.norm_read f

@[simp] theorem restriction_apply (f : Lp ℂ 2 μ) : C.restriction f = C.read f := rfl

end Chart

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure]
    {R δ τ : ℝ} {P : Kernel.Profile ν} {v : E}
    {S D : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem nested {a b : ℝ} {x c : E} (hx : x ∈ Metric.ball c a)
    (hb : a + δ ≤ b) : Metric.ball x δ ⊆ Metric.ball c b := by
  intro y hy
  rw [Metric.mem_ball] at hx hy ⊢
  linarith only [dist_triangle y x c, hx, hy, hb]

/-- Values of both Euclidean operators on a smaller ball depend only on
the input in its δ-neighborhood. -/
theorem locality (P : Kernel.Profile ν) (hv : ‖v‖ ≤ 1) (hd : 0 < δ)
    {a b : ℝ} {c : E} (hab : a + δ ≤ b) {f g : Lp ℂ 2 ν}
    (h : Agree f g (Metric.ball c b)) :
    Agree (P.smooth δ f) (P.smooth δ g) (Metric.ball c a) ∧
    Agree (P.gradient hv δ f) (P.gradient hv δ g) (Metric.ball c a) := by
  have hk (x : E) (hx : x ∈ Metric.ball c a) (K : E → E → ℝ)
      (hz : ∀ y ∉ Metric.ball x δ, K x y = 0) :
      Schur.applyKernel ν K f x = Schur.applyKernel ν K g x := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    by_cases he : y ∈ Metric.ball x δ
    · rw [hy (nested hx hab he)]
    · rw [hz y he, zero_smul, zero_smul]
  constructor
  · filter_upwards [P.smooth_ae hd f, P.smooth_ae hd g] with x hf hg hx
    rw [hf, hg]
    exact hk x hx _ fun y hy => (P.zero_outside hd
      (show x ∉ Metric.ball y δ by rwa [Metric.mem_ball, dist_comm]) v).1
  · rw [Kernel.Profile.gradient, dif_pos hd, _root_.smul_apply, _root_.smul_apply]
    let B := (P.gradient_bounds hv hd).operator
    filter_upwards [Lp.coeFn_smul (-Complex.I) (B f), Lp.coeFn_smul (-Complex.I) (B g),
      (P.gradient_bounds hv hd).operator_ae f, (P.gradient_bounds hv hd).operator_ae g]
      with x hf hg hf' hg' hx
    rw [hf, hg, Pi.smul_apply, Pi.smul_apply, hf', hg']
    exact congrArg ((-Complex.I) • ·) (hk x hx _ fun y hy => (P.zero_outside hd
      (show x ∉ Metric.ball y δ by rwa [Metric.mem_ball, dist_comm]) v).2)

/-- The only compatibility checks are one-step formulas in a single chart
and finite propagation of each global operator. In particular, no identity
involving a product of two operators is assumed. -/
structure Patch (S D : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P : Kernel.Profile ν) (R : ℝ)
    extends Chart μ ν R where
  v : E
  unit : ‖v‖ ≤ 1
  localS : ∀ δ, 0 < δ → δ ≤ R → ∀ f, Agree (toChart.read (S δ f))
    (P.smooth δ (toChart.read f)) (Metric.ball center (3 * R))
  localD : ∀ δ, 0 < δ → δ ≤ R → ∀ f, Agree (toChart.read (D δ f))
    (P.gradient unit δ (toChart.read f)) (Metric.ball center (3 * R))
  propagate : ∀ δ, 0 < δ → δ ≤ R → ∀ a, R ≤ a → a ≤ 2 * R →
    ∀ f, Inside f (toChart.zone a) →
      Inside (S δ f) (toChart.zone (a + δ)) ∧ Inside (D δ f) (toChart.zone (a + δ))

namespace Patch

variable (B : Patch S D P R)

theorem first_step (hd : 0 < δ) (hδ : δ ≤ R) {f : Lp ℂ 2 μ}
    (hf : Inside f (B.zone R)) :
    B.read (S δ f) = P.smooth δ (B.read f) ∧
    B.read (D δ f) = P.gradient B.unit δ (B.read f) := by
  have hs : ∀ᵐ x ∂ν, B.read f x ≠ 0 → Metric.ball x δ ⊆ Metric.ball B.center (3 * R) := by
    filter_upwards [B.read_inside hf] with x hx hn
    exact nested (hx hn) (by linarith)
  have hm : MeasurableSet (Metric.ball B.center (3 * R)) := Metric.isOpen_ball.measurableSet
  have h₁ := P.smoothOn_ae hm hd (B.read f)
  rw [P.smoothOn_eq hm hd hs] at h₁
  have h₂ := P.gradientOn_ae hm B.unit hd (B.read f)
  rw [P.gradientOn_eq hm B.unit hd hs] at h₂
  obtain ⟨hS, hD⟩ := B.propagate δ hd hδ R le_rfl (by linarith) f hf
  have hm' := B.zone_mono (show R + δ ≤ 3 * R by linarith)
  constructor
  · apply (B.localS δ hd hδ f).eq (B.read_inside (hS.mono hm'))
    filter_upwards [h₁] with x hx hn
    by_contra ho
    exact hn (hx.trans (Set.indicator_of_notMem ho _))
  · apply (B.localD δ hd hδ f).eq (B.read_inside (hD.mono hm'))
    filter_upwards [h₂] with x hx hn
    by_contra ho
    exact hn (hx.trans (Set.indicator_of_notMem ho _))

/-- Inner input localized at the larger scale. The full output is equal,
with no condition on the other vector in a pairing. -/
theorem source (hd : 0 < δ) (hδ : δ ≤ R) (ht : 0 < τ) (hτ : τ ≤ R)
    {f : Lp ℂ 2 μ} (hf : Inside f (B.zone R)) :
    S δ (D τ f) = D δ (S τ f) := by
  obtain ⟨hS, hD⟩ := B.propagate τ ht hτ R le_rfl (by linarith) f hf
  have hg := B.propagate δ hd hδ (R + τ) (by linarith) (by linarith)
  have hsub := B.zone_mono (show R + τ + δ ≤ 3 * R by linarith)
  apply B.read_eq (show 3 * R ≤ 4 * R by linarith)
    ((hg _ hD).1.mono hsub) ((hg _ hS).2.mono hsub)
  obtain ⟨hs, hd'⟩ := B.first_step ht hτ hf
  filter_upwards [B.localS δ hd hδ (D τ f), B.localD δ hd hδ (S τ f)] with x h₁ h₂ hx
  rw [h₁ hx, h₂ hx, hs, hd', P.smooth_gradient P B.unit hd ht]

/-- Outer test localized at the larger scale. Only values of the inner
operation on the intermediate ball are used. -/
theorem target (hd : 0 < δ) (hδ : δ ≤ R) (ht : 0 < τ) (hτ : τ ≤ R)
    (f : Lp ℂ 2 μ) {g : Lp ℂ 2 μ} (hg : Inside g (B.zone R)) :
    ⟪S δ (D τ f), g⟫_ℂ = ⟪D δ (S τ f), g⟫_ℂ := by
  have hg' := hg.mono (B.zone_mono (show R ≤ 4 * R by linarith))
  rw [← B.read_inner _ _ hg', ← B.read_inner (D δ (S τ f)) _ hg']
  refine Agree.inner ?_ (B.read_inside hg)
  have hb : R + δ ≤ 3 * R := by linarith
  have h₁ := (locality P B.unit hd hb (B.localD τ ht hτ f)).1
  have h₂ := (locality P B.unit hd hb (B.localS τ ht hτ f)).2
  filter_upwards [B.localS δ hd hδ (D τ f), B.localD δ hd hδ (S τ f), h₁, h₂]
    with x hs hg'' hx hy he
  have hx' := Metric.ball_subset_ball (show R ≤ 3 * R by linarith) he
  rw [hs hx', hg'' hx', hx he, hy he, P.smooth_gradient P B.unit hd ht]

theorem symmetry (he : ∀ x, P.ρ (-x) = P.ρ x) (hd : 0 < δ) (hδ : δ ≤ R)
    {f : Lp ℂ 2 μ} (hf : Inside f (B.zone R)) (g : Lp ℂ 2 μ) :
    ⟪g, S δ f⟫_ℂ = ⟪S δ g, f⟫_ℂ := by
  have hS := (B.propagate δ hd hδ R le_rfl (by linarith) f hf).1
  rw [← B.read_inner g _ (hS.mono (B.zone_mono (show R + δ ≤ 4 * R by linarith))),
    ← B.read_inner (S δ g) f (hf.mono (B.zone_mono (show R ≤ 4 * R by linarith))),
    (B.first_step hd hδ hf).1, ← P.symmetry he hd]
  exact ((B.localS δ hd hδ g).inner
    (B.read_inside (hf.mono (B.zone_mono (show R ≤ 3 * R by linarith))))).symm

end Patch

/-- A separate countable cover is allowed for each scale. Only the
support of inputs passing the cutoff must be covered. -/
structure Atlas (ι : Type*) (S D : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (cut : ℝ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (P : Kernel.Profile ν) where
  chart : ∀ R : ℝ, 0 < R → ι → Patch S D P R
  cover : ∀ R (hR : 0 < R) f, cut R f = 0 →
    ∀ᵐ x ∂μ, f x ≠ 0 → ∃ i, x ∈ (chart R hR i).zone R

namespace Atlas
open ContinuousLinearMap

variable {cut : ℝ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ} (A : Atlas ι S D cut P)
include A

theorem symmetry (he : ∀ x, P.ρ (-x) = P.ρ x)
    (δ : ℝ) (hd : 0 < δ) (f : Lp ℂ 2 μ) (hf : cut δ f = 0) (g : Lp ℂ 2 μ) :
    ⟪S δ f, g⟫_ℂ = ⟪f, S δ g⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_conj_symm f, ← adjoint_inner_left]
  congr 1
  apply inner_of_cover (fun i => (A.chart δ hd i).measurable_zone δ) (A.cover δ hd f hf)
  intro i u hu
  rw [adjoint_inner_left]
  exact (A.chart δ hd i).symmetry he hd le_rfl hu g

/-- Compare the scales before choosing which vector to localize. -/
theorem exchange (hd : 0 < δ) (ht : 0 < τ) {f z : Lp ℂ 2 μ}
    (hf : cut τ f = 0) (hz : cut δ z = 0) :
    ⟪S δ (D τ f), z⟫_ℂ = ⟪D δ (S τ f), z⟫_ℂ := by
  rcases le_total τ δ with h | h
  · apply inner_of_cover (fun i => (A.chart δ hd i).measurable_zone δ) (A.cover δ hd z hz)
    intro i u hu
    exact (A.chart δ hd i).target hd le_rfl ht h f hu
  · rw [← inner_conj_symm, ← inner_conj_symm (D δ (S τ f)),
      ← adjoint_inner_left, ← adjoint_inner_left (D τ),
      ← adjoint_inner_left (D δ), ← adjoint_inner_left (S τ)]
    congr 1
    apply inner_of_cover (fun i => (A.chart τ ht i).measurable_zone τ) (A.cover τ ht f hf)
    intro i u hu
    simp only [adjoint_inner_left, (A.chart τ ht i).source hd h ht le_rfl hu]

/-- The exact interior field of the smoothing structure. -/
theorem interior {F : Averages.Flow (Lp ℂ 2 μ)} (p : Packet F cut)
    (δ : ℝ) (hd : 0 < δ) (z : Lp ℂ 2 μ) (hz : cut δ z = 0) :
    ⟪S δ (D p.r p.g), z⟫_ℂ = ⟪D δ (S p.r p.g), z⟫_ℂ :=
  A.exchange hd p.pos p.supp hz

end Atlas

end Patching

namespace Patching

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} {ν : Measure E}

/-- A row or column is controlled by a single Euclidean majorant in
coordinates whose image measure is at most the reference measure. Both
the coordinate map and its domain may depend on the row or column. -/
def Dominated (μ : Measure X) (ν : Measure E) (k : X → ℝ) (F : E → ℝ) : Prop :=
  ∃ (A : Set X) (φ : X → E), MeasurableSet A ∧ Measurable φ ∧
    (μ.restrict A).map φ ≤ ν ∧
    ∀ᵐ x ∂μ, ‖k x‖ ≤ A.indicator (fun y => ‖F (φ y)‖) x

theorem Dominated.bound {k : X → ℝ} {F : E → ℝ}
    (h : Dominated μ ν k F) (hk : Measurable k) (hi : Integrable F ν) :
    Integrable k μ ∧ (∫ x, ‖k x‖ ∂μ) ≤ ∫ y, ‖F y‖ ∂ν := by
  obtain ⟨A, φ, hA, hφ, hm, hle⟩ := h
  have hi' := hi.norm.mono_measure hm
  have hc : Integrable (A.indicator (fun y => ‖F (φ y)‖)) μ :=
    (integrable_indicator_iff hA).mpr
      ((integrable_map_measure hi'.aestronglyMeasurable hφ.aemeasurable).mp hi')
  have hint := hc.mono' hk.aestronglyMeasurable hle
  refine ⟨hint, (integral_mono_ae hint.norm hc hle).trans ?_⟩
  rw [integral_indicator hA, ← integral_map hφ.aemeasurable hi'.aestronglyMeasurable]
  exact integral_mono_measure hm (Eventually.of_forall fun _ => norm_nonneg _) hi.norm

/-- The same majorant controls both directions. The resulting norm
estimate is independent of the number of charts or their overlap. -/
structure Control (μ : Measure X) (ν : Measure E) (K : X → X → ℝ) (F : E → ℝ) : Prop where
  measurable : Measurable (uncurry K)
  row : ∀ᵐ x ∂μ, Dominated μ ν (K x) F
  col : ∀ᵐ y ∂μ, Dominated μ ν (fun x => K x y) F

theorem Control.bounds {K : X → X → ℝ} {F : E → ℝ} (h : Control μ ν K F)
    (hi : Integrable F ν) :
    Schur.Bounds μ μ K (∫ y, ‖F y‖ ∂ν) (∫ y, ‖F y‖ ∂ν) := by
  have hn : 0 ≤ ∫ y, ‖F y‖ ∂ν := integral_nonneg fun y => norm_nonneg (F y)
  refine ⟨h.measurable.aestronglyMeasurable, hn, hn, ?_, ?_⟩
  · filter_upwards [h.row] with x hx
    exact hx.bound (h.measurable.comp (measurable_const.prodMk measurable_id)) hi
  · filter_upwards [h.col] with y hy
    exact hy.bound (h.measurable.comp (measurable_id.prodMk measurable_const)) hi

open Mollifier

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [ν.IsAddHaarMeasure] {P : Kernel.Profile ν} {δ : ℝ} {K : X → X → ℝ}

/-- A scalar upper envelope that works for a variable unit direction. -/
def envelope (P : Kernel.Profile ν) (δ : ℝ) (x : E) : ℝ :=
  δ⁻¹ * dilate (fun z => ‖fderiv ℝ P.ρ z‖) δ x

omit [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem directional_le (P : Kernel.Profile ν) (δ : ℝ) {v : E} (hv : ‖v‖ ≤ 1) (x y : E) :
    ‖directional P.ρ δ v x y‖ ≤ ‖envelope P δ (x - y)‖ := by
  rw [directional_eq P.regular, envelope, kernel, dilate, dilate]
  simp only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
  exact ((fderiv ℝ P.ρ _).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

theorem smooth_bounds (hd : 0 < δ) (h : Control μ ν K (dilate P.ρ δ)) :
    Schur.Bounds μ μ K 1 1 := by
  have hi : Integrable (dilate P.ρ δ) ν :=
    ((integrable_comp_smul_iff ν P.ρ (inv_ne_zero hd.ne')).mpr P.integrable).const_mul _
  simpa only [integral_norm_dilate ν P.ρ hd, Real.norm_of_nonneg (P.nonneg _), P.mass]
    using h.bounds hi

theorem gradient_bounds (hd : 0 < δ) (h : Control μ ν K (envelope P δ)) :
    Schur.Bounds μ μ K (P.cost / δ) (P.cost / δ) := by
  have hi := ((P.regular.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := ν) (P.compact.fderiv ℝ)).norm
  have hi' : Integrable (envelope P δ) ν :=
    (((integrable_comp_smul_iff ν _ (inv_ne_zero hd.ne')).mpr hi).const_mul _).const_mul _
  have he : (∫ x, ‖envelope P δ x‖ ∂ν) = P.cost / δ := by
    simp only [envelope, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    rw [integral_const_mul, integral_norm_dilate ν _ hd, div_eq_inv_mul]
    simp only [Kernel.Profile.cost, Real.norm_of_nonneg (norm_nonneg _)]
  simpa only [he] using h.bounds hi'

variable [SFinite μ]

/-- Global spatial kernels, with bounds checked in local coordinates. -/
structure Family (μ : Measure X) (P : Kernel.Profile ν) where
  K : ℝ → X → X → ℝ
  G : ℝ → X → X → ℝ
  smooth : ∀ δ, 0 < δ → Control μ ν (K δ) (dilate P.ρ δ)
  derivative : ∀ δ, 0 < δ → Control μ ν (G δ) (envelope P δ)

namespace Family

variable (M : Family μ P)

def S (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if hd : 0 < δ then (smooth_bounds hd (M.smooth δ hd)).operator else 0

def D (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if hd : 0 < δ then (-Complex.I) • (gradient_bounds hd (M.derivative δ hd)).operator else 0

theorem contraction (δ : ℝ) (hd : 0 < δ) (f : Lp ℂ 2 μ) : ‖M.S δ f‖ ≤ ‖f‖ := by
  simpa only [S, dif_pos hd, one_mul] using (smooth_bounds hd (M.smooth δ hd)).operator_le f

theorem gradient (δ : ℝ) (hd : 0 < δ) (f : Lp ℂ 2 μ) :
    δ * ‖M.D δ f‖ ≤ P.cost * ‖f‖ := by
  rw [D, dif_pos hd, _root_.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h := mul_le_mul_of_nonneg_left
    ((gradient_bounds hd (M.derivative δ hd)).operator_le f) hd.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h

theorem S_ae (hd : 0 < δ) (f : Lp ℂ 2 μ) :
    ⇑(M.S δ f) =ᵐ[μ] Schur.applyKernel μ (M.K δ) f := by
  rw [S, dif_pos hd]
  exact (smooth_bounds hd (M.smooth δ hd)).operator_ae f

theorem D_ae (hd : 0 < δ) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, M.D δ f x = (-Complex.I) • Schur.applyKernel μ (M.G δ) f x := by
  rw [D, dif_pos hd, _root_.smul_apply]
  have h := gradient_bounds hd (M.derivative δ hd)
  filter_upwards [Lp.coeFn_smul (-Complex.I) (h.operator f), h.operator_ae f] with x hx he
  rw [hx, Pi.smul_apply, he]

/-- Finite propagation at the operator level follows from the two kernels
vanishing when the radial coordinates are separated. -/
theorem propagate {size : X → ℝ} (hd : 0 < δ)
    (hband : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, size y + δ < size x → M.K δ x y = 0 ∧ M.G δ x y = 0)
    {a : ℝ} (f : Lp ℂ 2 μ) (hf : Inside f {x | size x < a}) :
    Inside (M.S δ f) {x | size x < a + δ} ∧ Inside (M.D δ f) {x | size x < a + δ} := by
  have hz : ∀ᵐ x ∂μ, a + δ ≤ size x → M.S δ f x = 0 ∧ M.D δ f x = 0 := by
    filter_upwards [hband, M.S_ae hd f, M.D_ae hd f] with x hx hs hg h
    have he : ∀ᵐ y ∂μ, M.K δ x y • f y = (0 : ℂ) ∧ M.G δ x y • f y = (0 : ℂ) := by
      filter_upwards [hx, hf] with y hy hf'
      by_cases hzero : f y = 0
      · simp only [hzero, smul_zero, and_self]
      have hl : size y < a := hf' hzero
      obtain ⟨h₁, h₂⟩ := hy (by linarith)
      simp only [h₁, h₂, zero_smul, and_self]
    rw [hs, hg]
    have hG : Schur.applyKernel μ (M.G δ) f x = 0 :=
      integral_eq_zero_of_ae (he.mono fun _ hy => hy.2)
    rw [hG, smul_zero]
    exact ⟨integral_eq_zero_of_ae (he.mono fun _ hy => hy.1), rfl⟩
  exact ⟨hz.mono fun _ hx hn => lt_of_not_ge fun he => hn (hx he).1,
    hz.mono fun _ hx hn => lt_of_not_ge fun he => hn (hx he).2⟩

variable {R : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [ν.IsAddHaarMeasure] [SFinite μ] in
/-- A single change of variables in the integral identifies a local
operator. The global kernel must vanish off the chart for these targets. -/
private theorem read_formula (C : Chart μ ν R) {k : E → E → ℝ}
    {c : ℂ} {f w : Lp ℂ 2 μ} {u : Lp ℂ 2 ν}
    (hm : Measurable (uncurry K))
    (hw : ∀ᵐ x ∂μ, w x = c • Schur.applyKernel μ K f x)
    (hu : ∀ᵐ y ∂ν, u y = c • Schur.applyKernel ν k (C.read f) y)
    (hlocal : ∀ᵐ y ∂ν, y ∈ Metric.ball C.center (3 * R) →
      (∀ᵐ z ∂ν.restrict C.domain, K (C.place y) (C.place z) = k y z) ∧
      (∀ᵐ x ∂μ, x ∉ C.zone (4 * R) → K (C.place y) x = 0)) :
    Agree (C.read w) u (Metric.ball C.center (3 * R)) := by
  have h := C.preserve.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (s := {x | C.size x < 4 * R}) hw)
  filter_upwards [C.read_ae w, hu, hlocal, (ae_restrict_iff' C.domain_meas).mp h]
    with y hy hy' hyk hw' hin
  have hyC : y ∈ C.domain := C.buffer (Metric.ball_subset_ball (by
    have hR := dist_nonneg (x := y) (y := C.center)
    rw [Metric.mem_ball] at hin
    linarith) hin)
  obtain ⟨hk, hfar⟩ := hyk hin
  rw [hy, Set.indicator_of_mem hyC, comp_apply, hw' hyC, hy']
  apply congrArg (c • ·)
  let g := fun x => K (C.place y) x • f x
  have hgm : AEStronglyMeasurable g ((ν.restrict C.domain).map C.place) := by
    rw [C.preserve.map_eq]
    have hm' : Measurable (K (C.place y)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact (hm'.aestronglyMeasurable.smul (Lp.memLp f).aestronglyMeasurable).restrict
  calc
    _ = ∫ x, (C.zone (4 * R)).indicator g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfar] with x hx
      by_cases h₁ : x ∈ C.zone (4 * R)
      · rw [Set.indicator_of_mem h₁]
      · rw [Set.indicator_of_notMem h₁, hx h₁, zero_smul]
    _ = ∫ z, C.domain.indicator (g ∘ C.place) z ∂ν := by
      rw [integral_indicator (C.measurable_zone _), integral_indicator C.domain_meas]
      exact Eq.trans (by rw [C.preserve.map_eq]; rfl)
        (integral_map C.preserve.measurable.aemeasurable hgm)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [C.read_ae f, (ae_restrict_iff' C.domain_meas).mp hk] with z hz he
      rw [hz]
      by_cases h₁ : z ∈ C.domain
      · simp only [Set.indicator_of_mem h₁, g, comp_apply, he h₁]
      · simp only [Set.indicator_of_notMem h₁, smul_zero]

/-- The patch hypotheses can all be checked on the kernels themselves:
finite propagation and equality in a single chart at each scale. -/
def patch (C : Chart μ ν R) {v : E} (hv : ‖v‖ ≤ 1)
    (hband : ∀ δ, 0 < δ → δ ≤ R → ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      δ < |C.size x - C.size y| → M.K δ x y = 0 ∧ M.G δ x y = 0)
    (hlocal : ∀ δ, 0 < δ → δ ≤ R → ∀ᵐ y ∂ν, y ∈ Metric.ball C.center (3 * R) →
      ∀ᵐ z ∂ν.restrict C.domain,
        M.K δ (C.place y) (C.place z) = kernel P.ρ δ y z ∧
        M.G δ (C.place y) (C.place z) = directional P.ρ δ v y z) :
    Patch M.S M.D P R := by
  have hpair (δ : ℝ) (hd : 0 < δ) (hδ : δ ≤ R) :
      ∀ᵐ y ∂ν, y ∈ Metric.ball C.center (3 * R) →
        ∀ᵐ x ∂μ, x ∉ C.zone (4 * R) → M.K δ (C.place y) x = 0 ∧ M.G δ (C.place y) x = 0 := by
    have h := C.preserve.quasiMeasurePreserving.ae
      (ae_restrict_of_ae (s := {x | C.size x < 4 * R}) (hband δ hd hδ))
    filter_upwards [(ae_restrict_iff' C.domain_meas).mp h,
      (ae_restrict_iff' C.domain_meas).mp C.radial] with y hy hr hin
    have hyC := C.buffer (Metric.ball_subset_ball (show 3 * R ≤ 4 * R by linarith) hin)
    filter_upwards [hy hyC] with x hx hout
    apply hx
    have hsize : 4 * R ≤ C.size x := le_of_not_gt hout
    rw [Metric.mem_ball] at hin
    rw [hr hyC]
    linarith only [neg_le_abs (dist y C.center - C.size x), hsize, hin, hδ]
  refine ⟨C, v, hv, ?_, ?_, ?_⟩
  · intro δ hd hδ f
    refine read_formula C (K := M.K δ) (k := kernel P.ρ δ) (c := 1) (f := f)
      (M.smooth δ hd).measurable ?_ ?_ ?_
    · simp only [one_smul]
      exact M.S_ae hd f
    · simp only [one_smul]
      exact P.smooth_ae hd (C.read f)
    · filter_upwards [hlocal δ hd hδ, hpair δ hd hδ] with y hy he hin
      exact ⟨(hy hin).mono fun _ h => h.1, (he hin).mono fun _ h h' => (h h').1⟩
  · intro δ hd hδ f
    refine read_formula C (k := directional P.ρ δ v)
      (M.derivative δ hd).measurable (M.D_ae hd f) ?_ ?_
    · filter_upwards [P.gradient_ae hv hd (u := C.read f) EventuallyEq.rfl] with y hy
      rw [hy, fderiv_applyKernel P.regular P.small hd
        ((Lp.memLp (C.read f)).locallyIntegrable (by norm_num))]
    · filter_upwards [hlocal δ hd hδ, hpair δ hd hδ] with y hy he hin
      exact ⟨(hy hin).mono fun _ h => h.2, (he hin).mono fun _ h h' => (h h').2⟩
  · intro δ hd hδ a _ _ f hf
    refine M.propagate (size := C.size) hd ?_ f hf
    filter_upwards [hband δ hd hδ] with x hx
    filter_upwards [hx] with y hy h
    exact hy (lt_of_lt_of_le (by linarith) (le_abs_self _))

end Family
end Patching
end Billiards
