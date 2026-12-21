import Billiards.Spatial
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# A vanishing weak gradient on a spatial chart

The unknown may take values in a Banach space, in particular angular L².
Mollification takes place strictly inside the chart. At no stage does
integration by parts cross the boundary. All directions are tested against
compactly supported smooth real functions.
-/

open MeasureTheory MeasureTheory.Measure Filter Topology Set ContinuousLinearMap Metric Function
open scoped Convolution ContDiff

noncomputable section

namespace Billiards.LocalConstancy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure E} {U : Set E} {f : E → H}

/-- Distributional vanishing of every spatial directional derivative. -/
def WeakZero (μ : Measure E) (U : Set E) (f : E → H) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∀ v : E, (∫ y, fderiv ℝ ψ y v • f y ∂μ) = 0

theorem WeakZero.indicator (hf : WeakZero μ U f) {s : Set E} (hs : s ⊆ U) :
    WeakZero μ s (s.indicator f) := by
  intro ψ hψ hc hsub v
  rw [← hf ψ hψ hc (hsub.trans hs) v]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    by_cases h : y ∈ s
    · rw [indicator_of_mem h]
    · rw [fderiv_of_notMem_tsupport ℝ (mt (@hsub y) h)]
      simp

variable [BorelSpace E]

/-- A spanning family of directional tests suffices. The integrability
needed for additivity follows on the support of each test separately. -/
theorem WeakZero.of_span (hi : LocallyIntegrableOn f U μ)
    {S : Set E} (hS : Submodule.span ℝ S = ⊤)
    (hz : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ v ∈ S, (∫ y, fderiv ℝ ψ y v • f y ∂μ) = 0) : WeakZero μ U f := by
  intro ψ hψ hc hs v
  have hint (w : E) : Integrable (fun y => fderiv ℝ ψ y w • f y) μ := by
    have hsub : support (fun y => fderiv ℝ ψ y w • f y) ⊆ tsupport ψ := by
      intro y hy
      by_contra h
      exact hy (by simp [fderiv_of_notMem_tsupport ℝ h])
    apply (integrableOn_iff_integrable_of_support_subset hsub).mp
    exact (hi.integrableOn_compact_subset hs hc.isCompact).continuousOn_smul
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn) hc.isCompact
  have hv : v ∈ Submodule.span ℝ S := by rw [hS]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem w hw => exact hz ψ hψ hc hs w hw
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, add_smul, integral_add (hint a) (hint b), ha, hb, add_zero]
  | smul a w _ hw =>
    simp only [map_smul, smul_eq_mul, ← smul_smul, integral_smul, hw, smul_zero]

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- Testing on a translated and reflected mollifier gives the genuine
Fréchet derivative of a convolution, with the sign from reflection. -/
theorem WeakZero.derivative (hf : WeakZero μ U f) (hi : LocallyIntegrable f μ)
    (b : ContDiffBump (0 : E)) (x : E) (hx : closedBall x b.rOut ⊆ U) :
    HasFDerivAt (b.normed μ ⋆[lsmul ℝ ℝ, μ] f) (0 : E →L[ℝ] H) x := by
  let L := (lsmul ℝ ℝ (E := H)).flip
  have hs : ContDiff ℝ ∞ (b.normed μ) := b.contDiff_normed
  have hd : ContDiff ℝ 1 (b.normed μ) := hs.of_le (by simp)
  have hc : HasCompactSupport (b.normed μ) := b.hasCompactSupport_normed
  let ψ : E → ℝ := b.normed μ ∘ fun y => x - y
  have hψ : ContDiff ℝ ∞ ψ := hs.comp (contDiff_const.sub contDiff_id)
  have hsp : tsupport ψ ⊆ closedBall x b.rOut := by
    apply (tsupport_comp_subset_preimage (b.normed μ) (continuous_const.sub continuous_id)).trans
    rw [b.tsupport_normed_eq]
    intro y hy
    simpa [mem_closedBall, dist_eq_norm_sub, norm_sub_rev] using hy
  have hcp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x b.rOut)
      ((subset_tsupport ψ).trans hsp)
  have hv (y v : E) : fderiv ℝ ψ y v = -(fderiv ℝ (b.normed μ) (x - y) v) := by
    have h₁ : HasFDerivAt (fun t : E => x - t) (-(ContinuousLinearMap.id ℝ E)) y :=
      (hasFDerivAt_id y).const_sub x
    have h₂ := ((hd.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y h₁
    change fderiv ℝ (b.normed μ ∘ fun t : E => x - t) y v = _
    rw [h₂.fderiv, ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg]
    rfl
  have hder : (f ⋆[L.precompR E, μ] fderiv ℝ (b.normed μ)) x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [convolution_precompR_apply L hi (hc.fderiv ℝ) (hd.continuous_fderiv one_ne_zero),
      convolution_def]
    have htest := hf ψ hψ hcp (hsp.trans hx) v
    simp only [hv, neg_smul, integral_neg, neg_eq_zero] at htest
    exact htest
  rw [← convolution_flip]
  have hd' := hc.hasFDerivAt_convolution_right L hi hd x
  rwa [hder] at hd'

variable [CompleteSpace H]

/-- Local constancy on a smaller ball. Local integrability on the original
open set suffices, because the convolution only uses the cutoff on the
larger closed ball and the limit is taken at Lebesgue points. -/
theorem WeakZero.ball_constant (hf : WeakZero μ U f) (hi : LocallyIntegrableOn f U μ)
    {x : E} {R : ℝ} (hR : 0 < R) (hs : closedBall x R ⊆ U) :
    ∃ a : H, ∀ᵐ y ∂μ, y ∈ ball x (R / 2) → f y = a := by
  let g := (closedBall x R).indicator f
  have hg : LocallyIntegrable g μ :=
    ((hi.integrableOn_compact_subset hs (isCompact_closedBall x R)).integrable_indicator
      measurableSet_closedBall).locallyIntegrable
  let b : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => by dsimp [b]; linarith
  let G (n : ℕ) : E → H := (b n).normed μ ⋆[lsmul ℝ ℝ, μ] g
  have lim : ∀ᵐ y ∂μ, Tendsto (fun n => G n y) atTop (𝓝 (g y)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb hratio hg
  have hpos := isOpen_ball.measure_ne_zero μ
    (show (ball x (R / 2)).Nonempty from ⟨x, mem_ball_self (half_pos hR)⟩)
  obtain ⟨z, hz, hzlim⟩ := exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae lim)
  refine ⟨g z, ?_⟩
  filter_upwards [lim] with y hylim hy
  have he : g y = f y := indicator_of_mem
    (show y ∈ closedBall x R by
      apply mem_closedBall.mpr
      exact (mem_ball.mp hy).le.trans (half_le_self hR.le)) _
  rw [← he]
  apply tendsto_nhds_unique_of_eventuallyEq hylim hzlim
  filter_upwards [hb.eventually (gt_mem_nhds (half_pos hR))] with n hn
  have hd (p : E) (hp : p ∈ ball x (R / 2)) :
      HasFDerivAt (G n) (0 : E →L[ℝ] H) p := by
    refine (hf.indicator hs).derivative hg _ _ ?_
    intro q hq
    apply mem_closedBall.mpr
    have hp' := mem_ball.mp hp
    have hq' := mem_closedBall.mp hq
    change (b n).rOut < R / 2 at hn
    linarith only [dist_triangle q p x, hn, hp', hq']
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x (R / 2)).isPreconnected
    (fun p hp => (hd p hp).differentiableAt.differentiableWithinAt)
    (fun p hp => (hd p hp).fderiv) hy hz

/-- The ambient Haar measure keeps point-dependent exceptional sets separate. -/
theorem WeakZero.local_constant (hf : WeakZero μ U f) (hi : LocallyIntegrableOn f U μ)
    (ho : IsOpen U) (x : U) :
    ∃ (W : Set E) (a : H), IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧
      ∀ᵐ y ∂μ, y ∈ W → f y = a := by
  obtain ⟨R, hR, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
  obtain ⟨a, ha⟩ := hf.ball_constant hi hR hs
  refine ⟨ball x.val (R / 2), a, isOpen_ball, mem_ball_self (half_pos hR), ?_, ha⟩
  exact (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (half_le_self hR.le))).trans hs

/-- A connected chart has one constant value almost everywhere.
No convexity assumption on the domain is required. -/
theorem WeakZero.constant (hf : WeakZero μ U f) (hi : LocallyIntegrableOn f U μ)
    (ho : IsOpen U) (hc : IsConnected U) :
    ∃! a : H, ∀ᵐ y ∂μ, y ∈ U → f y = a := by
  choose W a hW hx _ha he using hf.local_constant hi ho
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have agree {A B : Set E} {a b : H}
      (heA : ∀ᵐ y ∂μ, y ∈ A → f y = a) (heB : ∀ᵐ y ∂μ, y ∈ B → f y = b)
      (hp : μ (A ∩ B) ≠ 0) : a = b := by
    obtain ⟨y, hy, h₁, h₂⟩ := exists_mem_of_measure_ne_zero_of_ae hp
      (ae_restrict_of_ae (heA.and heB))
    exact (h₁ hy.1).symm.trans (h₂ hy.2)
  have hloc : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      ((hW x).eventually_mem (hx x))] with y hy
    exact agree (he y) (he x) (((hW y).inter (hW x)).measure_ne_zero μ
      ⟨y.val, hx y, hy⟩)
  obtain ⟨z, hz⟩ := hc.nonempty
  let x₀ : U := ⟨z, hz⟩
  have hcover : U ⊆ ⋃ x, W x := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx _⟩
  obtain ⟨s, hs, hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    W hW hcover
  have hall : ∀ᵐ y ∂μ, ∀ i ∈ s, y ∈ W i → f y = a i :=
    (ae_ball_iff hs).mpr fun i _ => he i
  have hconst : ∀ᵐ y ∂μ, y ∈ U → f y = a x₀ := by
    filter_upwards [hall] with y hy hU
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hcov hU)
    exact (hy i hi hiy).trans (hloc.apply_eq_of_preconnectedSpace i x₀)
  exact ⟨a x₀, hconst, fun b hb =>
    agree hb hconst (by rw [inter_self]; exact ho.measure_ne_zero μ hc.nonempty)⟩

/-- Apply the vector-valued lemma to angular L² and recover the spatial
factorization as a product-measure identity. -/
theorem factor {V : Type*} [MeasurableSpace V] {ν : Measure V} [SFinite ν]
    {F : E × V → ℂ} (hF : Measurable F) {g : E → Lp ℂ 2 ν}
    (hsec : ∀ᵐ x ∂μ, x ∈ U → ∀ᵐ v ∂ν, F (x, v) = g x v)
    (hg : WeakZero μ U g) (hi : LocallyIntegrableOn g U μ)
    (ho : IsOpen U) (hc : IsConnected U) :
    ∃ a : Lp ℂ 2 ν, ∀ᵐ p ∂μ.prod ν, p.1 ∈ U → F p = a p.2 := by
  obtain ⟨a, ha, _⟩ := hg.constant hi ho hc
  refine ⟨a, ?_⟩
  have hm : MeasurableSet {p : E × V | p.1 ∈ U → F p = a p.2} := by
    simp only [imp_iff_not_or]
    exact (measurable_fst ho.measurableSet).compl.union
      (measurableSet_eq_fun hF ((Lp.stronglyMeasurable a).measurable.comp measurable_snd))
  apply (ae_prod_iff_ae_ae hm).mpr
  filter_upwards [ha, hsec] with x hx he
  by_cases h : x ∈ U
  · have hp := he h
    rw [hx h] at hp
    exact hp.mono fun _ hh _ => hh
  · exact Eventually.of_forall fun _ hy => (h hy).elim

section AngularTests

variable {V : Type*} [MeasurableSpace V] {ν : Measure V} [SFinite ν]
  {F : E × V → ℂ}

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Cauchy–Schwarz on a compact patch times the entire velocity space. -/
theorem integrable_pairing (hm : MemLp F 2 ((μ.restrict U).prod ν))
    (a : Lp ℂ 2 ν) {k : Set E} (hk : k ⊆ U) (hkc : IsCompact k) :
    Integrable (fun p => inner ℂ (F p) (a p.2)) ((μ.restrict k).prod ν) := by
  haveI : IsFiniteMeasure (μ.restrict k) := isFiniteMeasure_restrict.mpr hkc.measure_lt_top.ne
  have hm' : MemLp F 2 ((μ.restrict k).prod ν) :=
    hm.mono_measure (Measure.prod_mono (Measure.restrict_mono hk le_rfl) le_rfl)
  simp only [RCLike.inner_apply]
  exact ((Lp.memLp a).comp_snd _).integrable_mul hm'.star

/-- For an L² phase function it suffices to test the scalar angular
coefficients against spatial derivatives in a spanning family. The
integrability of every scalar coefficient follows from the product L² bound. -/
theorem factor_of_weak_tests (hF : Measurable F) (hm : MemLp F 2 ((μ.restrict U).prod ν))
    (ho : IsOpen U) (hc : IsConnected U) {test : ℕ → Lp ℂ 2 ν} (hd : DenseRange test)
    {S : Set E} (hS : Submodule.span ℝ S = ⊤)
    (ht : ∀ n, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ w ∈ S, (∫ y, fderiv ℝ ψ y w •
        (∫ v, inner ℂ (F (y, v)) (test n v) ∂ν) ∂μ) = 0) :
    ∃! a : Lp ℂ 2 ν, Spatial.Represents μ ν F U a := by
  have hp := ho.measure_ne_zero μ hc.nonempty
  haveI : NeZero (μ.restrict U) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
  have hconst (n : ℕ) : ∃ c : ℂ, ∀ᵐ x ∂μ.restrict U,
      (∫ v, inner ℂ (F (x, v)) (test n v) ∂ν) = c := by
    let g := fun x => ∫ v, inner ℂ (F (x, v)) (test n v) ∂ν
    have hi : LocallyIntegrableOn g U μ := by
      rw [locallyIntegrableOn_iff ho.isLocallyClosed]
      intro k hk hkc
      exact (integrable_pairing hm (test n) hk hkc).integral_prod_left
    obtain ⟨c, he, _⟩ := (WeakZero.of_span hi hS (ht n)).constant hi ho hc
    exact ⟨c, (ae_restrict_iff' ho.measurableSet).mpr he⟩
  obtain ⟨a, ha⟩ := Spatial.from_scalar_tests hF hm hd hconst
  have hra := (Spatial.represents_iff_restrict ho.measurableSet).mpr ha
  exact ⟨a, hra, fun _ hb => Spatial.unique hb hra hp⟩

/-- Direct product version with smooth spatial and L² angular tests.
No separate assumption of integrability of the test pairings is required. -/
theorem factor_of_product_tests (hF : Measurable F) (hm : MemLp F 2 ((μ.restrict U).prod ν))
    (ho : IsOpen U) (hc : IsConnected U) {test : ℕ → Lp ℂ 2 ν} (hd : DenseRange test)
    {S : Set E} (hS : Submodule.span ℝ S = ⊤)
    (ht : ∀ n, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ w ∈ S, (∫ p, fderiv ℝ ψ p.1 w • inner ℂ (F p) (test n p.2) ∂μ.prod ν) = 0) :
    ∃! a : Lp ℂ 2 ν, Spatial.Represents μ ν F U a := by
  apply factor_of_weak_tests hF hm ho hc hd hS
  intro n ψ hψ hcomp hs w hw
  let d := fun y => fderiv ℝ ψ y w
  have hdc : Continuous d := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (hcomp.fderiv_apply ℝ w).exists_bound_of_continuous hdc
  let G := fun p : E × V => d p.1 • inner ℂ (F p) (test n p.2)
  have hg : Integrable G (μ.prod ν) := by
    have hsub : support G ⊆ tsupport ψ ×ˢ (univ : Set V) := by
      intro p hp
      refine ⟨?_, mem_univ _⟩
      by_contra h
      exact hp (by simp [G, d, fderiv_of_notMem_tsupport ℝ h])
    apply (integrableOn_iff_integrable_of_support_subset hsub).mp
    unfold IntegrableOn
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact (integrable_pairing hm (test n) hs hcomp.isCompact).bdd_smul C
      (hdc.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC p.1)
  have hz := ht n ψ hψ hcomp hs w hw
  change (∫ p, G p ∂μ.prod ν) = 0 at hz
  rw [integral_prod G hg] at hz
  simpa only [G, d, integral_smul] using hz

end AngularTests

end Billiards.LocalConstancy
