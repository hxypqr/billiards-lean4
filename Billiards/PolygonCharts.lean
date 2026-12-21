import Billiards.LocalConstancy
import Billiards.PolygonFlow
import Billiards.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weak spatial tests on the polygonal double

Use one planar chart for the open sheet and one connected unfolded chart
for each side. The latter carries both halves in the same coordinates.
Bounded measure distortion controls pullback in L². Parametrizations pull
back null sets, so comparisons need no trace on an edge.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Billiards.Polygon

open Billiards.Velocity

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X} {v : S → Direction}
    {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ} {P : Folding ν μ ψ φ}

abbrev AngleL2 := Lp ℂ 2 (volume : Measure Direction)

/-- A chart can be extended arbitrarily outside its open set. Its measure
bound allows normalization of the doubled measure by a fixed factor. -/
structure PlaneChart (ν : Measure X) where
  U : Set ℂ
  isOpen : IsOpen U
  connected : IsConnected U
  place : ℂ × Direction → X
  measurable : Measurable place
  c : ENNReal
  pos : 0 < c
  finite : c ≠ ⊤
  bound : ((volume.restrict U).prod volume).map place ≤ c • ν

namespace PlaneChart

variable (C : PlaneChart ν)

/-- Liouville measure in local coordinates. -/
def phase : Measure (ℂ × Direction) := (volume.restrict C.U).prod volume

theorem memLp (F : Lp ℂ 2 ν) : MemLp (F ∘ C.place) 2 C.phase := by
  apply (memLp_map_measure_iff (Lp.stronglyMeasurable F).aestronglyMeasurable
    C.measurable.aemeasurable).mp
  exact ((Lp.memLp F).smul_measure C.finite).mono_measure C.bound

/-- A reference parametrization with specified angular coordinate. -/
structure Parametrizes {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) (x : Z → X) (θ : Z → Direction) where
  coord : Z → ℂ
  qmp : Measure.QuasiMeasurePreserving (fun z => (coord z, θ z)) ρ C.phase
  place_eq : ∀ᵐ z ∂ρ, C.place (coord z, θ z) = x z

/-- Pair with a product of an angular test and a spatial derivative. -/
def pairing (F : Lp ℂ 2 ν) (b : AngleL2) (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  ∫ p : ℂ × Direction, fderiv ℝ g p.1 w • ⟪F (C.place p), b p.2⟫_ℂ ∂volume.prod volume

/-- Only the two real coordinate directions are tested. -/
def Tests (test : ℕ → AngleL2) (F : Lp ℂ 2 ν) : Prop :=
  ∀ k, ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ C.U →
    ∀ w ∈ ({1, Complex.I} : Set ℂ), C.pairing F (test k) g w = 0

theorem axes_span : Submodule.span ℝ ({1, Complex.I} : Set ℂ) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  rw [← h]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem factor {test : ℕ → AngleL2} (hd : DenseRange test)
    {F : Lp ℂ 2 ν} (ht : C.Tests test F) :
    ∃ b : AngleL2, ∀ᵐ p ∂C.phase, F (C.place p) = b p.2 := by
  obtain ⟨b, hb, _⟩ := LocalConstancy.factor_of_product_tests
    ((Lp.stronglyMeasurable F).measurable.comp C.measurable) (C.memLp F)
    C.isOpen C.connected hd axes_span ht
  exact ⟨b, (Spatial.represents_iff_restrict C.isOpen.measurableSet).mp hb⟩

theorem Parametrizes.transfer {C : PlaneChart ν} {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} {x : Z → X} {θ : Z → Direction} (e : C.Parametrizes ρ x θ)
    {F : Lp ℂ 2 ν} {b : AngleL2} (h : ∀ᵐ p ∂C.phase, F (C.place p) = b p.2) :
    ∀ᵐ z ∂ρ, F (x z) = b (θ z) := by
  filter_upwards [e.qmp.ae h, e.place_eq] with z hz he
  rw [← he]
  exact hz

theorem qmp : Measure.QuasiMeasurePreserving C.place C.phase ν :=
  ⟨C.measurable, (Measure.absolutelyContinuous_of_le C.bound).trans
    Measure.smul_absolutelyContinuous⟩

/-- Bounded pullback, with its normalization controlled by the chart bound. -/
def pull : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 C.phase := by
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 C.phase := {
    toFun := fun F => (C.memLp F).toLp _
    map_add' := by
      intro F G
      apply Lp.ext
      refine (C.memLp (F + G)).coeFn_toLp.trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      filter_upwards [C.qmp.ae (Lp.coeFn_add F G), (C.memLp F).coeFn_toLp,
        (C.memLp G).coeFn_toLp] with p hp hf hg
      exact hp.trans (congrArg₂ (· + ·) hf.symm hg.symm)
    map_smul' := by
      intro r F
      apply Lp.ext
      refine (C.memLp (r • F)).coeFn_toLp.trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul r _).symm
      filter_upwards [C.qmp.ae (Lp.coeFn_smul r F), (C.memLp F).coeFn_toLp] with p hp hf
      exact hp.trans (congrArg (r • ·) hf.symm) }
  apply L.mkContinuous (C.c ^ (1 / (2 : ENNReal)).toReal).toReal
  intro F
  change ‖(C.memLp F).toLp _‖ ≤ _
  rw [Lp.norm_toLp, ← eLpNorm_map_measure (Lp.stronglyMeasurable F).aestronglyMeasurable
    C.measurable.aemeasurable]
  refine (ENNReal.toReal_mono ((Lp.memLp F).smul_measure C.finite).2.ne
    (eLpNorm_mono_measure F C.bound)).trans ?_
  rw [eLpNorm_smul_measure_of_ne_zero C.pos.ne', smul_eq_mul, ENNReal.toReal_mul, Lp.norm_def]

theorem pull_ae (F : Lp ℂ 2 ν) : ⇑(C.pull F) =ᵐ[C.phase] F ∘ C.place :=
  (C.memLp F).coeFn_toLp

/-- A derivative of a compactly supported spatial test times any angular L²
vector is in L², even if the full coordinate patch is unbounded. -/
theorem tensor_memLp (b : AngleL2) {d : ℂ → ℝ} (hd : Continuous d)
    (hc : HasCompactSupport d) :
    MemLp (fun p => d p.1 • b p.2) 2 C.phase := by
  let H := fun p : ℂ × Direction => d p.1 • b p.2
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hd
  let A := tsupport d ×ˢ (Set.univ : Set Direction)
  have he : A.indicator H = H := by
    ext p
    by_cases h : p.1 ∈ tsupport d
    · exact Set.indicator_of_mem (show p ∈ A from ⟨h, Set.mem_univ _⟩) H
    · simp [A, H, h, image_eq_zero_of_notMem_tsupport h]
  suffices hm : MemLp H 2 (volume.prod volume) from
    hm.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [← he, memLp_indicator_iff_restrict
    ((isClosed_tsupport d).measurableSet.prod MeasurableSet.univ)]
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  haveI : IsFiniteMeasure (volume.restrict (tsupport d)) :=
    isFiniteMeasure_restrict.mpr hc.isCompact.measure_lt_top.ne
  apply ((Lp.memLp b).comp_snd _).of_le_mul (c := K)
  · exact ((hd.measurable.comp measurable_fst).smul
      ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by
      dsimp only [H]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

theorem test_memLp (b : AngleL2) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (w : ℂ) :
    MemLp (fun p => fderiv ℝ g p.1 w • b p.2) 2 C.phase :=
  C.tensor_memLp b ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ w)

/-- The adjoint extends product tests to the double. This handles any
constant normalization factor in the coordinate volume. -/
theorem dual (b : AngleL2) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ C.U) (w : ℂ) :
    ∃ y : Lp ℂ 2 ν, ∀ F, ⟪F, y⟫_ℂ = C.pairing F b g w := by
  let H := (C.test_memLp b hg hc w).toLp _
  refine ⟨ContinuousLinearMap.adjoint C.pull H, fun F => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  let L := fun p : ℂ × Direction => fderiv ℝ g p.1 w • ⟪F (C.place p), b p.2⟫_ℂ
  have h : (∫ p, ⟪C.pull F p, H p⟫_ℂ ∂C.phase) = ∫ p, L p ∂C.phase := by
    apply integral_congr_ae
    filter_upwards [C.pull_ae F, (C.test_memLp b hg hc w).coeFn_toLp] with p hp ht
    dsimp only [H, L]
    rw [hp, ht, Function.comp_apply, Complex.real_smul, ← smul_eq_mul, inner_smul_right,
      Complex.real_smul]
  rw [h]
  have hp : C.phase = (volume.prod volume).restrict (C.U ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hp]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p h
  have hs' : p.1 ∉ tsupport g := fun h' => h ⟨hs h', Set.mem_univ _⟩
  simp [L, fderiv_of_notMem_tsupport ℝ hs']

/-- A local integration-by-parts identity on smoothed packets. The two
dual vectors can depend on the Fourier mode and on the product test.
This condition makes no assertion about eigenfunctions or flat vectors. -/
def PacketTests (A : DoubleAnalysis ν ψ 0) (test : ℕ → AngleL2) : Prop :=
  ∀ k, ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ C.U →
    ∀ w ∈ ({1, Complex.I} : Set ℂ), ∀ j : ℤ, ∃ z t : Lp ℂ 2 ν, ∀ p,
      ⟪(A.calculus.modes p).P j, z⟫_ℂ + ⟪(A.calculus.modes p).Q j, t⟫_ℂ =
        C.pairing ((A.calculus.modes p).u j) (test k) g w

/-- Each mode vanishes against the adjoint test by flatness. Fourier
reconstruction then yields the full distributional identity. -/
theorem tests_of_flat {test : ℕ → AngleL2} {A : DoubleAnalysis ν ψ 0}
    (ht : C.PacketTests A test) {F : Lp ℂ 2 ν} (hF : A.calculus.Flat F) :
    C.Tests test F := by
  intro k g hg hc hs w hw
  obtain ⟨y, hy⟩ := C.dual (test k) hg hc hs w
  rw [← hy F]
  have hz (j : ℤ) : ⟪A.calculus.proj j F, y⟫_ℂ = 0 := by
    obtain ⟨z, t, he⟩ := ht k g hg hc hs w hw j
    exact hF j z t y (fun p => (he p).trans (hy _).symm)
  have hsum : HasSum (fun _ : ℤ => (0 : ℂ)) ⟪y, F⟫_ℂ := by
    apply ((innerSL ℂ y).hasSum (A.calculus.reconstruct F)).congr_fun
    intro j
    exact (inner_eq_zero_symm.mp (hz j)).symm
  exact inner_eq_zero_symm.mp (hsum.unique hasSum_zero)

open scoped ComplexConjugate

theorem continuous_velocity : Continuous velocity := by
  have he : velocity = fun v => (Real.Angle.cos v : ℂ) +
      (Real.Angle.sin v : ℂ) * Complex.I := by
    funext v
    exact (Complex.re_add_im (velocity v)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)

/-- A unit-modulus phase can be moved onto the angular test. This constructs
one dual vector valid for all packets at once. -/
theorem shift_dual (T : Lp ℂ 2 C.phase) {h : Direction → ℂ}
    (hh : Continuous h) (hn : ∀ x, ‖h x‖ = 1) :
    ∃ z : Lp ℂ 2 ν, ∀ (R : Lp ℂ 2 ν) (D : Lp ℂ 2 C.phase),
      (∀ᵐ p ∂C.phase, C.pull R p = h p.2 * D p) → ⟪R, z⟫_ℂ = ⟪D, T⟫_ℂ := by
  have ht : MemLp (fun p => h p.2 * T p) 2 C.phase := by
    apply (Lp.memLp T).of_le_mul (c := 1)
    · exact ((hh.measurable.comp measurable_snd).mul
        (Lp.stronglyMeasurable T).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by simp [hn]
  refine ⟨ContinuousLinearMap.adjoint C.pull (ht.toLp _), fun R D he => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he, ht.coeFn_toLp] with p hp ht'
  rw [hp, ht', RCLike.inner_apply, RCLike.inner_apply, map_mul,
    mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  simp

/-- The chart formula from the polygon paper. The vectors `dx` and `dy`
are the weak Cartesian derivatives of a smoothed angular mode, tested by
ordinary compactly supported scalar functions times angular L² vectors. -/
def CartesianModes (A : DoubleAnalysis ν ψ 0) (test : ℕ → AngleL2) : Prop :=
  ∀ p j, ∃ dx dy : Lp ℂ 2 C.phase,
    (∀ᵐ r ∂C.phase, C.pull ((A.calculus.modes p).P j) r =
      velocity r.2 * (((2 : ℂ)⁻¹ • (dx - Complex.I • dy)) r)) ∧
    (∀ᵐ r ∂C.phase, C.pull ((A.calculus.modes p).Q j) r =
      conj (velocity r.2) * (((2 : ℂ)⁻¹ • (dx + Complex.I • dy)) r)) ∧
    ∀ k, ∀ g : ℂ → ℝ, ∀ (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g),
      tsupport g ⊆ C.U →
      let T := (C.tensor_memLp (test k) hg.continuous hc).toLp _
      ⟪dx, T⟫_ℂ = -C.pairing ((A.calculus.modes p).u j) (test k) g 1 ∧
      ⟪dy, T⟫_ℂ = -C.pairing ((A.calculus.modes p).u j) (test k) g Complex.I

/-- Cancel the two opposite angular shifts. Mathlib conjugates the first
slot of the inner product, so the second derivative uses `i z` and `-i t`. -/
theorem packetTests_of_cartesian {A : DoubleAnalysis ν ψ 0} {test : ℕ → AngleL2}
    (h : C.CartesianModes A test) : C.PacketTests A test := by
  intro k g hg hc hs w hw j
  let T := (C.tensor_memLp (test k) hg.continuous hc).toLp _
  obtain ⟨z, hz⟩ := C.shift_dual T continuous_velocity norm_velocity
  obtain ⟨t, ht⟩ := C.shift_dual T (h := fun r => conj (velocity r))
    (Complex.continuous_conj.comp continuous_velocity) (fun r => by simp [norm_velocity])
  have he (p) :
      ⟪(A.calculus.modes p).P j, z⟫_ℂ =
        (-C.pairing ((A.calculus.modes p).u j) (test k) g 1 -
          Complex.I * C.pairing ((A.calculus.modes p).u j) (test k) g Complex.I) / 2 ∧
      ⟪(A.calculus.modes p).Q j, t⟫_ℂ =
        (-C.pairing ((A.calculus.modes p).u j) (test k) g 1 +
          Complex.I * C.pairing ((A.calculus.modes p).u j) (test k) g Complex.I) / 2 := by
    obtain ⟨dx, dy, hp, hq, hi⟩ := h p j
    obtain ⟨hx, hy⟩ := hi k g hg hc hs
    rw [hz _ _ hp, ht _ _ hq]
    simp only [inner_smul_left, inner_sub_left, inner_add_left, T, hx, hy, map_inv₀,
      map_ofNat, Complex.conj_I]
    constructor <;> ring
  rcases hw with rfl | hw
  · refine ⟨-z, -t, fun p => ?_⟩
    rw [inner_neg_right, inner_neg_right, (he p).1, (he p).2]
    ring
  · have hw' : w = Complex.I := hw
    subst w
    refine ⟨Complex.I • z, -Complex.I • t, fun p => ?_⟩
    rw [inner_smul_right, inner_smul_right, (he p).1, (he p).2]
    linear_combination
      -C.pairing ((A.calculus.modes p).u j) (test k) g Complex.I * Complex.I_sq

end PlaneChart

namespace Charts

variable (B : Charts P η v a)

/-- The left and right halves map into the same planar chart before
folding. In these coordinates the second component is unchanged. -/
structure Atlas where
  sheet : PlaneChart ν
  side : Fin (n + 1) → PlaneChart ν
  first : sheet.Parametrizes μ B.first v
  left : ∀ i, (side i).Parametrizes (η.prod volume) (B.left i) Prod.snd
  right : ∀ i, (side i).Parametrizes (η.prod volume) (B.right i) Prod.snd

variable {B} (D : B.Atlas) {test : ℕ → AngleL2}

/-- The distributional hypotheses for one function on the double. -/
def Atlas.Tests (D : B.Atlas) (test : ℕ → AngleL2) (F : Lp ℂ 2 ν) : Prop :=
  D.sheet.Tests test F ∧ ∀ i, (D.side i).Tests test F

/-- Distributional tests on connected charts give the angular data needed
for descent, with a single coefficient on both sides of each seam. -/
theorem local_of_tests (hd : DenseRange test) {F : Lp ℂ 2 ν} (ht : D.Tests test F) :
    B.LocallyAngular F := by
  obtain ⟨b, hb⟩ := D.sheet.factor hd ht.1
  refine ⟨⟨b, Lp.memLp b, D.first.transfer hb⟩, fun i => ?_⟩
  obtain ⟨c, hc⟩ := (D.side i).factor hd (ht.2 i)
  exact ⟨c, (D.left i).transfer hc, (D.right i).transfer hc⟩

/-- Integration by parts on the sheet and across every unfolded edge. -/
def Atlas.PacketTests (D : B.Atlas) (A : DoubleAnalysis ν ψ 0) (test : ℕ → AngleL2) : Prop :=
  D.sheet.PacketTests A test ∧ ∀ i, (D.side i).PacketTests A test

theorem local_of_packet_tests (hd : DenseRange test) {A : DoubleAnalysis ν ψ 0}
    (ht : D.PacketTests A test) (F : Lp ℂ 2 ν) (hF : A.calculus.Flat F) :
    B.LocallyAngular F :=
  local_of_tests D hd ⟨D.sheet.tests_of_flat ht.1 hF,
    fun i => (D.side i).tests_of_flat (ht.2 i) hF⟩

/-- The polygon criterion with explicit chart and packet tests in place
of an angularity hypothesis. -/
theorem weakMixing_of_packet_tests [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    [NeZero η] [IsProbabilityMeasure μ] (A : ∀ r : ℝ, DoubleAnalysis ν ψ r)
    (hm : ∀ t, Measurable (φ t)) (hd : DenseRange test) (ht : D.PacketTests (A 0) test)
    (hv : Measure.QuasiMeasurePreserving v μ volume)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hw : FiniteWords μ φ v a)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    (WeaklyMixing μ φ ↔ ErgodicFlow μ φ) ∧
    (ErgodicFlow μ φ ↔ ∃ i, Irrational (β i / Real.pi)) ∧
    (WeaklyMixing μ φ ↔ ∃ i, Irrational (β i / Real.pi)) :=
  weakMixing_criterion B A hm (local_of_packet_tests D hd ht) hv hfull hw hturn

/-- Cartesian weak derivatives and the two explicit angular shift laws
on the sheet and on each unfolded edge suffice. -/
def Atlas.CartesianModes (D : B.Atlas) (A : DoubleAnalysis ν ψ 0) (test : ℕ → AngleL2) : Prop :=
  D.sheet.CartesianModes A test ∧ ∀ i, (D.side i).CartesianModes A test

theorem Atlas.CartesianModes.packetTests {D : B.Atlas} {A : DoubleAnalysis ν ψ 0}
    (h : D.CartesianModes A test) : D.PacketTests A test :=
  ⟨D.sheet.packetTests_of_cartesian h.1, fun i => (D.side i).packetTests_of_cartesian (h.2 i)⟩

theorem weakMixing_of_cartesian_modes [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    [NeZero η] [IsProbabilityMeasure μ] (A : ∀ r : ℝ, DoubleAnalysis ν ψ r)
    (hm : ∀ t, Measurable (φ t)) (hd : DenseRange test) (ht : D.CartesianModes (A 0) test)
    (hv : Measure.QuasiMeasurePreserving v μ volume)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hw : FiniteWords μ φ v a)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    (WeaklyMixing μ φ ↔ ErgodicFlow μ φ) ∧
    (ErgodicFlow μ φ ↔ ∃ i, Irrational (β i / Real.pi)) ∧
    (WeaklyMixing μ φ ↔ ∃ i, Irrational (β i / Real.pi)) :=
  weakMixing_of_packet_tests D A hm hd ht.packetTests hv hfull hw hturn

end Charts

end Billiards.Polygon
