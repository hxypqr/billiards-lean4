import Billiards.PolytopeFlow
import Billiards.Smoothing
import Billiards.ZeroJet
import Mathlib.MeasureTheory.Function.Holder

/-!
# From integration by parts on the smooth core to the polytope criterion

Each chart averages a lifted field with matrix-valued angular weights.
On folded functions the moments recover the spatial field times the
identity matrix. The chart equations extend from smooth triples to their
closed linear span. At a zero jet they imply weak spatial constancy on
the interior and also across each unfolded facet.
-/

noncomputable section
open scoped RealInnerProductSpace ContDiff
open MeasureTheory Metric Filter Set
open Billiards.Reflection Billiards.Polygon Billiards.Graph

namespace Billiards.Polytope

variable {E ι X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ι → E} {c : ι → ℝ} {Ω U : Set E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "I" => Fin (Module.finrank ℝ E)
local notation "A" => Lp ℂ 2 (sphericalProbability E)
local notation "W" => Lp A 2 (volume : Measure E)
local notation "basisE" => stdOrthonormalBasis ℝ E

/-- Hölder pairing with a spatial test, taking values in angular L². -/
private def testMap {φ : E → ℝ} (hφ : MemLp φ 2 volume) : W →L[ℂ] A :=
  (ContinuousLinearMap.lsmul ℂ (E := A) ℂ).lpPairing volume 2 2
    ((hφ.ofReal (K := ℂ)).toLp _)

private theorem testMap_apply {φ : E → ℝ} (hφ : MemLp φ 2 volume) (g : W) :
    testMap hφ g = ∫ x, φ x • g x := by
  rw [testMap, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(hφ.ofReal (K := ℂ)).coeFn_toLp] with x hx
  rw [hx]
  exact Complex.coe_smul _ _

/-- Fixed chart operators on the entire Hilbert space. The matrix of
weighted angular averages need only act diagonally on folded functions.
The divergence identity is checked just on the smooth graph core. -/
structure CoreChart (U : Set E) (core : Set (Jet H)) where
  moment : I → I → H →L[ℂ] W
  derivative : I → H × H →L[ℂ] W
  by_parts : ∀ z ∈ core, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∀ i : I,
      (∑ j : I, ∫ x, fderiv ℝ φ x (basisE j) • moment i j z.1 x) +
        (∫ x, φ x • derivative i z.2 x) = 0

/-- The integration by parts law follows from ordinary differentiation on
the smooth core. Representatives only have to agree on the compact set
being tested, so no boundary regularity of a zero extension is required. -/
def CoreChart.ofSmooth {core : Set (Jet H)}
    (moment : I → I → H →L[ℂ] W) (derivative : I → H × H →L[ℂ] W)
    (hloc : ∀ z ∈ core, ∀ i, ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ g : I → E → A, (∀ j, ContDiff ℝ 1 (g j)) ∧
        (∀ j, ∀ᵐ x ∂volume, x ∈ K → moment i j z.1 x = g j x) ∧
        ∀ᵐ x ∂volume, x ∈ K →
          derivative i z.2 x = ∑ j : I, fderiv ℝ (g j) x (basisE j)) :
    CoreChart U core where
  moment := moment
  derivative := derivative
  by_parts z hz φ hφ hc hs i := by
    obtain ⟨g, hg, hm, hd⟩ := hloc z hz i (tsupport φ) hc.isCompact hs
    have hint (j : I) :
        Integrable (fun x => φ x • fderiv ℝ (g j) x (basisE j)) volume :=
      (hφ.continuous.smul (((hg j).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hc.smul_right
    have hp (j : I) : (∫ x, φ x • fderiv ℝ (g j) x (basisE j)) =
        -(∫ x, fderiv ℝ φ x (basisE j) • moment i j z.1 x) := by
      have he : (∫ x, fderiv ℝ φ x (basisE j) • moment i j z.1 x) =
          ∫ x, fderiv ℝ φ x (basisE j) • g j x := by
        apply integral_congr_ae
        filter_upwards [hm j] with x hx
        by_cases h : x ∈ tsupport φ
        · rw [hx h]
        · simp [fderiv_of_notMem_tsupport ℝ h]
      rw [he]
      refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.lsmul ℝ (E := A) ℝ)
        (f := φ) (g := g j) (v := basisE j) ?_ (hint j) ?_
        (fun x _ => hφ.differentiable (by simp) x)
        (fun x _ => (hg j).differentiable one_ne_zero x)
      · exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
          (hg j).continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _).smul_right
      · exact (hφ.continuous.smul (hg j).continuous).integrable_of_hasCompactSupport hc.smul_right
    have he : (∫ x, φ x • derivative i z.2 x) =
        ∫ x, ∑ j : I, φ x • fderiv ℝ (g j) x (basisE j) := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      by_cases h : x ∈ tsupport φ
      · rw [hx h, Finset.smul_sum]
      · simp [image_eq_zero_of_notMem_tsupport h]
    rw [he, integral_finsetSum _ (fun j _ => hint j)]
    simp_rw [hp, Finset.sum_neg_distrib, add_neg_cancel]

namespace CoreChart

variable {core : Set (Jet H)} (B : CoreChart U core)

/-- A section is identified by the zeroth-order moments of its lift. -/
structure Section (w : H) (G : E × ↥(Metric.sphere (0 : E) 1) → ℂ) where
  measurable : Measurable G
  g : W
  represents : ∀ᵐ x ∂volume, x ∈ U → ∀ᵐ v ∂sphericalProbability E, G (x, v) = g x v
  diagonal : ∀ i j, B.moment i j w = if i = j then g else 0

/-- Each integration by parts identity extends to the closed linear span.
Continuity of the integral functionals follows from Hölder's inequality. -/
theorem by_parts_closure {z : Jet H} (hz : z ∈ (Submodule.span ℂ core).topologicalClosure)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (i : I) :
    (∑ j : I, ∫ x, fderiv ℝ φ x (basisE j) • B.moment i j z.1 x) +
      (∫ x, φ x • B.derivative i z.2 x) = 0 := by
  have ht : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd (j : I) : MemLp (fun x => fderiv ℝ φ x (basisE j)) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  let L : Jet H →L[ℂ] A := (∑ j : I, (testMap (hd j)).comp
    ((B.moment i j).comp (ContinuousLinearMap.fst ℂ H (H × H)))) +
      (testMap ht).comp ((B.derivative i).comp (ContinuousLinearMap.snd ℂ H (H × H)))
  have he (y : Jet H) : L y =
      (∑ j : I, ∫ x, fderiv ℝ φ x (basisE j) • B.moment i j y.1 x) +
        (∫ x, φ x • B.derivative i y.2 x) := by
    simp only [L, add_apply, sum_apply, ContinuousLinearMap.comp_apply, testMap_apply]
    rfl
  have hker : Submodule.span ℂ core ≤ L.toLinearMap.ker :=
    Submodule.span_le.mpr fun y hy =>
      LinearMap.mem_ker.mpr ((he y).trans (B.by_parts y hy φ hφ hc hs i))
  rw [← he]
  exact LinearMap.mem_ker.mp
    ((Submodule.span ℂ core).topologicalClosure_minimal hker L.isClosed_ker hz)

variable {B} {w : H} {G : E × ↥(Metric.sphere (0 : E) 1) → ℂ}

theorem Section.locallyIntegrable (S : B.Section w G) :
    LocallyIntegrableOn (⇑S.g) U volume :=
  ((Lp.memLp S.g).locallyIntegrable (by norm_num)).locallyIntegrableOn U

/-- At the zero jet the derivative term drops out. The diagonal moment
identities then give one test per basis vector, hence every direction. -/
theorem Section.weak (S : B.Section w G)
    (hz : (w, 0, 0) ∈ (Submodule.span ℂ core).topologicalClosure) :
    LocalConstancy.WeakZero volume U (⇑S.g) := by
  apply LocalConstancy.WeakZero.of_span S.locallyIntegrable (basisE).toBasis.span_eq
  intro φ hφ hc hs v hv
  obtain ⟨i, rfl⟩ := hv
  have ht := B.by_parts_closure hz hφ hc hs i
  change (∑ j : I, ∫ x, fderiv ℝ φ x (basisE j) • B.moment i j w x) +
    (∫ x, φ x • B.derivative i 0 x) = 0 at ht
  rw [map_zero, Finset.sum_eq_single i] at ht
  · simpa [S.diagonal] using ht
  · intro j _ hji
    simp [S.diagonal, Ne.symm hji]
  · simp

end CoreChart

variable {core : Set (Jet H)}

/-- One connected open chart crossing a facet. Both halves map back into
the physical table. Only the geometric chart and core identities are
inputs, so angular constancy on the chart is a conclusion. -/
structure CoreFacet (Ω : Set E) (core : Set (Jet H)) (R : E ≃ₗᵢ[ℝ] E) where
  chart : Set E
  connected : IsConnected chart
  isOpen : IsOpen chart
  patch : CoreChart chart core
  left : Set E
  right : Set E
  left_pos : volume left ≠ 0
  right_pos : volume right ≠ 0
  left_chart : left ⊆ chart
  right_chart : right ⊆ chart
  left_base : left ⊆ interior Ω
  T : E → E
  right_base : MapsTo T right (interior Ω)
  spatial : MeasurePreserving T volume volume

namespace CoreFacet

variable {R : E ≃ₗᵢ[ℝ] E} (B : CoreFacet Ω core R)

/-- The two restrictions of the unfolded section agree with the given
physical function away from the seam. -/
structure Trace (w : H) (G : E × ↥(Metric.sphere (0 : E) 1) → ℂ) where
  unfolded : E × ↥(Metric.sphere (0 : E) 1) → ℂ
  data : B.patch.Section w unfolded
  left_eq : ∀ᵐ p ∂(volume : Measure E).prod (sphericalProbability E),
    p.1 ∈ B.left → unfolded p = G p
  right_eq : ∀ᵐ p ∂(volume : Measure E).prod (sphericalProbability E),
    p.1 ∈ B.right → unfolded p = G (B.T p.1, R • p.2)

variable {B} {w : H} {G : E × ↥(Metric.sphere (0 : E) 1) → ℂ}

/-- The chart's weak equations also hold across the seam. -/
def Trace.unfolding [Nontrivial E] (D : B.Trace w G)
    (hz : (w, 0, 0) ∈ (Submodule.span ℂ core).topologicalClosure) :
    Spatial.Unfolding volume (sphericalProbability E) G (interior Ω) (fun v => R • v) where
  chart := B.chart
  connected := B.connected
  G := D.unfolded
  angular := by
    obtain ⟨a, ha⟩ := LocalConstancy.factor D.data.measurable D.data.represents
      (D.data.weak hz) D.data.locallyIntegrable B.isOpen B.connected
    exact fun x => ⟨B.chart, a, B.isOpen, x.property, Set.Subset.rfl, ha⟩
  left := B.left
  right := B.right
  left_pos := B.left_pos
  right_pos := B.right_pos
  left_chart := B.left_chart
  right_chart := B.right_chart
  left_base := B.left_base
  T := B.T
  right_base := B.right_base
  spatial := B.spatial
  velocity := measurePreserving_smul R (sphericalProbability E)
  left_eq := D.left_eq
  right_eq := D.right_eq

end CoreFacet

variable [MeasurableSpace X] {ν : Measure X} {ψ : ℝ → X → X} {Φ : ℝ → Z Ω → Z Ω}

/-- One fixed atlas for all physical inputs. Restriction and matching
across a facet are required for arbitrary lifts, independently of flatness. -/
structure CoreAtlas (n : ι → E) (Ω : Set E) {Φ : ℝ → Z Ω → Z Ω}
    (P : Folding ν (phaseProbability Ω) ψ Φ) (core : Set (Jet (Lp ℂ 2 ν))) where
  first : CoreChart (interior Ω) core
  facet : ∀ i, CoreFacet Ω core (mirror (n i))
  extend : Lp ℂ 2 (phaseProbability Ω) → E × ↥(Metric.sphere (0 : E) 1) → ℂ
  physical : ∀ f : Lp ℂ 2 (phaseProbability Ω),
    ∀ᵐ p ∂phaseProbability Ω, f p = extend f (p.1.val, p.2)
  restrict : ∀ f, first.Section (Lp.compMeasurePreserving P.fold P.preserve f) (extend f)
  match_facet : ∀ f i, (facet i).Trace
    (Lp.compMeasurePreserving P.fold P.preserve f) (extend f)

/-- Pass from zero-frequency graph closure to the sheet hypotheses,
including the angular conclusion on every unfolded facet chart. -/
def CoreAtlas.sheet [Nontrivial E] {P : Folding ν (phaseProbability Ω) ψ Φ}
    {K : Set (Jet (Lp ℂ 2 ν))} (B : CoreAtlas n Ω P K) (f : Lp ℂ 2 (phaseProbability Ω))
    (hz : (Lp.compMeasurePreserving P.fold P.preserve f, 0, 0) ∈
      (Submodule.span ℂ K).topologicalClosure) :
    Sheet n Ω f where
  G := B.extend f
  physical := B.physical f
  measurable := (B.restrict f).measurable
  g := (B.restrict f).g
  represents := (B.restrict f).represents
  weak := (B.restrict f).weak hz
  locallyIntegrable := (B.restrict f).locallyIntegrable
  facet i := (B.match_facet f i).unfolding hz

variable [Finite ι] {r : X → ℝ} {L T : ℝ} [Fact (0 < T)]
    [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [ν.WeaklyRegular]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]

/-- Smoothing data at every frequency and integration by parts on the
smooth core at frequency zero suffice for the spectral criterion. -/
theorem criterion_of_smoothing (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding ν (phaseProbability Ω) ψ Φ) (F : Regular.LocalFlow ν ψ r)
    (hm : ∀ t, Measurable (Φ t))
    (hdist : ∀ᵐ x ∂ν, infDist (P.fold x).1.val (skeleton Ω n c) ≤ r x)
    {seam : Set X} (hA : ν seam = 0)
    (hu : Itineraries.Unfolding F seam (fun x => (P.fold x).2.val)
      (fun u i => mirror (n i) u))
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x) (hL : 0 ≤ L)
    {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : ∀ (D : Koopman.Dynamics ν ψ) (ξ : ℝ),
      Smoothing (D.flow ξ) (Cutoff.projection ν F.radius L) ξ R)
    (atlas : ∀ D, CoreAtlas n Ω P (M D 0).core) :
    Criterion n Ω Φ := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  refine criterion_of_local_flow hdim hn hΩ hne hb P F hm hdist hA hu ho hL
    (fun D ξ => (M D ξ).koopman) ?_
  intro D f hf
  exact ⟨(atlas D).sheet f ((M D 0).zero_jet hf)⟩

end Billiards.Polytope
