import Billiards.Holonomy
import Billiards.Overlap
import Billiards.Parallel

/-!
# Cone surfaces, holonomy, and the zero eigenspace

The angular vector is recovered on positive-area charts. The atlas fixes
frames along chosen paths from a base disk. On overlaps other paths may
differ by an element of the countable holonomy group.
-/

noncomputable section
open MeasureTheory Filter
namespace Billiards.Cone
open Polygon Velocity

variable {ι X : Type*} [MeasurableSpace X] {ν : Measure X}
    {φ : ℝ → X → X} {H : AddSubgroup Direction}

/-- An angular coordinate obtained by a measurable choice of paths, and
an atlas of flat disks with transition rotations. -/
structure Atlas (ι : Type*) (T : Transport ν φ H) where
  chart : ι → PlaneChart ν
  base : ι
  connected : ConnectedCharts chart base H
  cover : ν ≪ Measure.sum (fun i => (chart i).phase.map (chart i).place)
  coord : ∀ i, ∀ᵐ p ∂(chart i).phase, ∃ a : H, T.dir ((chart i).place p) = a.val + p.2

variable [Countable ι] [Countable H] {T : Transport ν φ H}
    (B : Atlas ι T)

include B in
theorem descend {f : Lp ℂ 2 ν} {b : ι → AngleL2}
    (hb : ∀ i, ∀ᵐ p ∂(B.chart i).phase, f ((B.chart i).place p) = b i p.2) :
    ∃ a : angular H, ⇑f =ᵐ[ν] a.val ∘ T.dir := by
  obtain ⟨heq, hfix⟩ := B.connected.propagate hb
  let c := b B.base
  have hm : MemLp c 2 angleProbability :=
    (Lp.memLp c).smul_measure (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr circlePeriod.out).ne')
  have hv : ∀ᵐ v ∂(volume : Measure Direction), ∀ h : H, c (h.val + v) = c v :=
    ae_all_iff.mpr fun a => hfix _ a.property
  have hglobal : ⇑f =ᵐ[ν] c ∘ T.dir := by
    apply B.cover.ae_le
    apply Measure.ae_sum_iff.mpr
    intro i
    apply (ae_map_iff (B.chart i).measurable.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable
        ((Lp.stronglyMeasurable c).measurable.comp T.preserve.measurable))).mpr
    have ht : ∀ᵐ p ∂(B.chart i).phase, ∀ h : H, c (h.val + p.2) = c p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hv
    filter_upwards [B.coord i, hb i, ht] with p hp hf ht'
    obtain ⟨a, ha⟩ := hp
    rw [Function.comp_apply, ha, ht' a, hf, heq i]
  have hc : hm.toLp c ∈ angular H := by
    refine fixed_iff.mpr fun a => ?_
    have hh : ∀ᵐ v ∂angleProbability, c (a.val + v) = c v :=
      Measure.smul_absolutelyContinuous.ae_le (hfix _ a.property)
    filter_upwards [(measurePreserving_add_left angleProbability a.val).quasiMeasurePreserving.ae
      hm.coeFn_toLp, hm.coeFn_toLp, hh] with v hv₁ hv₂ h
    exact hv₁.trans (h.trans hv₂.symm)
  exact ⟨⟨_, hc⟩, hglobal.trans (T.preserve.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp.symm)⟩

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (A : ∀ ω : ℝ, DoubleAnalysis ν φ ω)
    {test : ℕ → AngleL2}

include B A in
theorem onto (hd : DenseRange test)
    (ht : ∀ i, (B.chart i).PacketTests (A 0) test) :
    Function.Surjective (T.parallel (A 0).dynamics) := by
  intro f
  have he : Eigenfunction ν φ 0 f.val := by
    intro t
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      using fixed_iff.mp f.property t
  have hf := (eigenfunction_rigidity (A 0).dynamics.preserve (A 0).measurable
    ((A 0).dynamics.twisted 0) (A 0).lipschitz (A 0).nonneg (A 0).tube
    (A 0).calculus he).1
  choose b hb using fun i => (B.chart i).factor hd ((B.chart i).tests_of_flat (ht i) hf)
  obtain ⟨a, ha⟩ := descend B hb
  exact ⟨a, Subtype.ext (Lp.ext ((T.parallel_ae _ a).trans ha.symm))⟩

/-- Parallel transport implements an isometric linear equivalence between
the holonomy-invariant angular subspace and the zero-frequency space. -/
def zeroFrequency (hd : DenseRange test)
    (ht : ∀ i, (B.chart i).PacketTests (A 0) test) :
    angular H ≃ₗᵢ[ℂ] invariant (A 0).dynamics :=
  LinearIsometryEquiv.ofSurjective _ (onto B A hd ht)

/-- The isometry is pointwise pullback up to a null set. -/
theorem zeroFrequency_ae (hd : DenseRange test)
    (ht : ∀ i, (B.chart i).PacketTests (A 0) test) (a : angular H) :
    ⇑(zeroFrequency B A hd ht a).val =ᵐ[ν] a.val ∘ T.dir :=
  T.parallel_ae _ a

include B A in
theorem criterion [IsProbabilityMeasure ν] (hd : DenseRange test)
    (ht : ∀ i, (B.chart i).PacketTests (A 0) test) :
    (∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 ν, Eigenfunction ν φ ω f → f = 0) ∧
    (WeaklyMixing ν φ ↔ ErgodicFlow ν φ) ∧
    (ErgodicFlow ν φ ↔ Dense (H : Set Direction)) ∧
    (WeaklyMixing ν φ ↔ Infinite H) := by
  have hn (ω : ℝ) (hω : ω ≠ 0) (f : Lp ℂ 2 ν) (he : Eigenfunction ν φ ω f) :
      f = 0 :=
    (eigenfunction_rigidity (A ω).dynamics.preserve (A ω).measurable
      ((A ω).dynamics.twisted ω) (A ω).lipschitz (A ω).nonneg (A ω).tube
      (A ω).calculus he).2 hω
  have hm := (A 0).dynamics.weaklyMixing_iff_ergodic hn
  have he := (T.ergodic_iff _ (onto B A hd ht)).trans (Holonomy.onlyConstants_iff H)
  exact ⟨hn, hm, he, (hm.trans he).trans (Holonomy.dense_iff_infinite H)⟩

end Billiards.Cone
