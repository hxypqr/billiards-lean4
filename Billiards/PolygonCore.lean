import Billiards.PolygonTable
import Billiards.Smoothing
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# From chart tests on a graph core to the polygon criterion

In the coordinates of the polygon paper, multiplying the raising derivative
by exp(-iθ) and the lowering derivative by exp(iθ) undoes both angular
shifts. The two Cartesian derivatives are then continuous functions of
the graph triple in the product L² topology. Thus integration by parts
only needs to be checked on a common core at frequency zero.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace Billiards.Polygon
open Regular

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ}
    {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X} {v : S → Direction}
    {test : ℕ → AngleL2}

namespace PlaneChart

variable (C : PlaneChart ν)

private theorem angular_memLp {h : Direction → ℂ} (hh : Continuous h)
    (hn : ∀ θ, ‖h θ‖ = 1) :
    MemLp (fun p => h p.2) ⊤ C.phase :=
  memLp_top_of_bound (hh.measurable.comp measurable_snd).aestronglyMeasurable 1
    (Eventually.of_forall fun p => (hn p.2).le)

/-- Pull back to a chart, then remove an angular phase. -/
private def unshift {h : Direction → ℂ} (hh : Continuous h) (hn : ∀ θ, ‖h θ‖ = 1) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 C.phase :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL C.phase ⊤ 2 2
    (C.angular_memLp hh hn).toLp).comp C.pull

private theorem unshift_ae {h : Direction → ℂ} (hh : Continuous h)
    (hn : ∀ θ, ‖h θ‖ = 1) (b : Lp ℂ 2 ν) :
    ∀ᵐ p ∂C.phase, C.unshift hh hn b p = h p.2 * C.pull b p := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (C.angular_memLp hh hn).toLp (C.pull b)
  filter_upwards [he, (C.angular_memLp hh hn).coeFn_toLp] with p hp hv
  rw [hv] at hp
  exact hp

private def minus : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 C.phase :=
  C.unshift (h := fun θ => conj (velocity θ))
    (Complex.continuous_conj.comp continuous_velocity) (fun θ => by simp [norm_velocity])

private def plus : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 C.phase :=
  C.unshift continuous_velocity norm_velocity

/-- Cartesian derivatives obtained by rotating a graph triple out of
the velocity-dependent frame. -/
def dx (u : Graph.Jet (Lp ℂ 2 ν)) : Lp ℂ 2 C.phase :=
  C.minus (Graph.P u) + C.plus (Graph.Q u)

def dy (u : Graph.Jet (Lp ℂ 2 ν)) : Lp ℂ 2 C.phase :=
  Complex.I • (C.minus (Graph.P u) - C.plus (Graph.Q u))

theorem continuous_dx : Continuous C.dx := by
  unfold dx Graph.P Graph.Q
  fun_prop

theorem continuous_dy : Continuous C.dy := by
  unfold dy Graph.P Graph.Q
  fun_prop

theorem raising (u : Graph.Jet (Lp ℂ 2 ν)) :
    ∀ᵐ r ∂C.phase, C.pull (Graph.P u) r =
      velocity r.2 * (((2 : ℂ)⁻¹ • (C.dx u - Complex.I • C.dy u)) r) := by
  have he : (2 : ℂ)⁻¹ • (C.dx u - Complex.I • C.dy u) = C.minus (Graph.P u) := by
    unfold dx dy
    rw [smul_smul, Complex.I_mul_I]
    module
  rw [he]
  unfold minus
  filter_upwards [C.unshift_ae (h := fun θ => conj (velocity θ))
    (Complex.continuous_conj.comp continuous_velocity) (fun θ => by simp [norm_velocity])
    (Graph.P u)] with r hr
  rw [hr, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_velocity]
  simp

theorem lowering (u : Graph.Jet (Lp ℂ 2 ν)) :
    ∀ᵐ r ∂C.phase, C.pull (Graph.Q u) r =
      conj (velocity r.2) * (((2 : ℂ)⁻¹ • (C.dx u + Complex.I • C.dy u)) r) := by
  have he : (2 : ℂ)⁻¹ • (C.dx u + Complex.I • C.dy u) = C.plus (Graph.Q u) := by
    unfold dx dy
    rw [smul_smul, Complex.I_mul_I]
    module
  rw [he]
  unfold plus
  filter_upwards [C.unshift_ae continuous_velocity norm_velocity (Graph.Q u)] with r hr
  rw [hr, ← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_velocity]
  simp

/-- Integration by parts in the two axes for a specified set of triples.
There are no packets and no Fourier indices in these tests. -/
def CoreTests (K : Set (Graph.Jet (Lp ℂ 2 ν))) (test : ℕ → AngleL2) : Prop :=
  ∀ u ∈ K, ∀ k, ∀ g : ℂ → ℝ, ∀ (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g),
    tsupport g ⊆ C.U →
    let T := (C.tensor_memLp (test k) hg.continuous hc).toLp _
    ⟪C.dx u, T⟫_ℂ = -C.pairing u.1 (test k) g 1 ∧
    ⟪C.dy u, T⟫_ℂ = -C.pairing u.1 (test k) g Complex.I

variable {C} {K : Set (Graph.Jet (Lp ℂ 2 ν))}

/-- The chart pairing against the spatial derivative is represented by
a fixed adjoint vector. All three coordinates may thus vary in L². -/
theorem CoreTests.extend (h : C.CoreTests K test) : C.CoreTests (closure K) test := by
  intro u hu k g hg hc hs
  let T := (C.tensor_memLp (test k) hg.continuous hc).toLp _
  have closed (D : Graph.Jet (Lp ℂ 2 ν) → Lp ℂ 2 C.phase) (hD : Continuous D)
      (w : ℂ) (hd : ∀ z ∈ K, ⟪D z, T⟫_ℂ = -C.pairing z.1 (test k) g w) :
      ⟪D u, T⟫_ℂ = -C.pairing u.1 (test k) g w := by
    obtain ⟨y, hy⟩ := C.dual (test k) hg hc hs w
    have hcl : IsClosed {z : Graph.Jet (Lp ℂ 2 ν) | ⟪D z, T⟫_ℂ = -⟪z.1, y⟫_ℂ} :=
      isClosed_eq (hD.inner continuous_const) (continuous_fst.inner continuous_const).neg
    rw [← hy]
    exact closure_minimal (fun z hz => (hd z hz).trans (congrArg Neg.neg (hy _).symm)) hcl hu
  exact ⟨closed C.dx C.continuous_dx 1 (fun z hz => (h z hz k g hg hc hs).1),
    closed C.dy C.continuous_dy Complex.I (fun z hz => (h z hz k g hg hc hs).2)⟩

/-- A graph realization of each smoothed mode transports the core tests
to the Cartesian identities on the whole chart. -/
theorem CoreTests.cartesianModes {A : DoubleAnalysis ν ψ 0}
    (h : C.CoreTests K test)
    (hm : ∀ p, ∃ s : ℤ → Graph.Jet (Lp ℂ 2 ν),
      Graph.modes s = A.calculus.modes p ∧ ∀ j, s j ∈ closure K) :
    C.CartesianModes A test := by
  intro p j
  obtain ⟨s, he, hs⟩ := hm p
  rw [← he]
  exact ⟨C.dx (s j), C.dy (s j), C.raising (s j), C.lowering (s j), h.extend _ (hs j)⟩


/-- Classical differentiability only in position for almost every angle.
The chosen representatives may depend on the angle. -/
def ClassicalDerivative (C : PlaneChart ν) (F D : Lp ℂ 2 C.phase) (w : ℂ) : Prop :=
  ∀ᵐ θ : Direction ∂volume, ∃ f : ℂ → ℂ, (∀ x ∈ C.U, DifferentiableAt ℝ f x) ∧
    ∀ᵐ x ∂volume.restrict C.U, F (x, θ) = f x ∧ D (x, θ) = fderiv ℝ f x w

private def integrand (F : Lp ℂ 2 C.phase) (b : AngleL2) (g : ℂ → ℝ) (p : ℂ × Direction) :
    ℂ := g p.1 • ⟪F p, b p.2⟫_ℂ

private theorem tensor_ae (F : Lp ℂ 2 C.phase) (b : AngleL2)
    {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ᵐ p ∂C.phase, ⟪F p, (C.tensor_memLp b hg hc).toLp _ p⟫_ℂ = integrand F b g p := by
  filter_upwards [(C.tensor_memLp b hg hc).coeFn_toLp] with p hp
  rw [hp, integrand, RCLike.inner_apply, RCLike.inner_apply, smul_mul_assoc]

private theorem product_integrable (F : Lp ℂ 2 C.phase) (b : AngleL2)
    {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ C.U) :
    Integrable (integrand F b g) (volume.prod volume) := by
  have hsub : Function.support (integrand F b g) ⊆ C.U ×ˢ Set.univ := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    by_contra h
    exact hr (by simp [integrand, image_eq_zero_of_notMem_tsupport (mt (@hs r.1) h)])
  rw [← integrableOn_iff_integrable_of_support_subset hsub, IntegrableOn,
    ← Measure.prod_restrict, Measure.restrict_univ]
  exact (L2.integrable_inner (𝕜 := ℂ) F ((C.tensor_memLp b hg hc).toLp _)).congr
    (tensor_ae F b hg hc)

private theorem tensor_inner (F : Lp ℂ 2 C.phase) (b : AngleL2)
    {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ C.U) :
    ⟪F, (C.tensor_memLp b hg hc).toLp _⟫_ℂ =
      ∫ p, integrand F b g p ∂volume.prod volume := by
  rw [L2.inner_def, integral_congr_ae (tensor_ae F b hg hc)]
  have he : C.phase = (volume.prod volume).restrict (C.U ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have h : p.1 ∉ tsupport g := fun h => hp ⟨hs h, Set.mem_univ _⟩
  simp [integrand, image_eq_zero_of_notMem_tsupport h]

private def coeff (b : ℂ) : ℝ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip.comp
    ((ContinuousLinearMap.mul ℝ ℂ b).comp Complex.conjCLE.toContinuousLinearMap)).flip

private theorem slice_by_parts {F D : Lp ℂ 2 C.phase} {w : ℂ}
    (h : C.ClassicalDerivative F D w) (b : AngleL2)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ C.U) :
    ⟪D, (C.tensor_memLp b hg.continuous hc).toLp _⟫_ℂ =
      -⟪F, (C.test_memLp b hg hc w).toLp _⟫_ℂ := by
  let d := fun x => fderiv ℝ g x w
  have hd : Continuous d := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs' : tsupport d ⊆ C.U := (tsupport_fderiv_apply_subset ℝ w).trans hs
  have h₁ := product_integrable D b hg.continuous hc hs
  have h₂ := product_integrable F b hd (hc.fderiv_apply ℝ w) hs'
  have h₃ := product_integrable F b hg.continuous hc hs
  rw [tensor_inner D b hg.continuous hc hs]
  change _ = -⟪F, (C.tensor_memLp b hd (hc.fderiv_apply ℝ w)).toLp _⟫_ℂ
  rw [tensor_inner F b hd (hc.fderiv_apply ℝ w) hs', integral_prod_symm _ h₁,
    integral_prod_symm _ h₂, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h, h₁.prod_left_ae, h₂.prod_left_ae, h₃.prod_left_ae] with θ hθ hD hF hG
  obtain ⟨f, hf, he⟩ := hθ
  have hq := (ae_restrict_iff' C.isOpen.measurableSet).mp he
  have eq (q : ℂ → ℝ) (hsq : tsupport q ⊆ C.U) (A : Lp ℂ 2 C.phase) (u : ℂ → ℂ)
      (hu : ∀ᵐ x ∂volume, x ∈ C.U → A (x, θ) = u x) :
      (fun x => integrand A b q (x, θ)) =ᵐ[volume] fun x => coeff (b θ) (q x) (u x) := by
    filter_upwards [hu] with x hx
    by_cases hm : x ∈ tsupport q
    · dsimp only [integrand]
      rw [hx (hsq hm), RCLike.inner_apply]
      rfl
    · simp [integrand, image_eq_zero_of_notMem_tsupport hm]
  have e₁ := eq g hs D (fun x => fderiv ℝ f x w) (hq.mono fun _ hx ht => (hx ht).2)
  have e₂ := eq d hs' F f (hq.mono fun _ hx ht => (hx ht).1)
  have e₃ := eq g hs F f (hq.mono fun _ hx ht => (hx ht).1)
  rw [integral_congr_ae e₁, integral_congr_ae e₂]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := coeff (b θ)) (f := g) (g := f) (v := w) (hF.congr e₂) (hD.congr e₁)
    (hG.congr e₃) (fun x _ => hg.differentiable (by simp) x) (fun x hx => hf x (hs hx))


/-- On each angular slice, classical differentiation in the interior is
sufficient. Only the test has to be compactly supported. -/
theorem ClassicalDerivative.by_parts {F : Lp ℂ 2 ν} {D : Lp ℂ 2 C.phase} {w : ℂ}
    (h : C.ClassicalDerivative (C.pull F) D w) (b : AngleL2)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ C.U) :
    ⟪D, (C.tensor_memLp b hg.continuous hc).toLp _⟫_ℂ = -C.pairing F b g w := by
  rw [slice_by_parts h b hg hc hs, L2.inner_def]
  congr 1
  let L := fun p : ℂ × Direction => fderiv ℝ g p.1 w • ⟪F (C.place p), b p.2⟫_ℂ
  have he : (fun p => ⟪C.pull F p, (C.test_memLp b hg hc w).toLp _ p⟫_ℂ) =ᵐ[C.phase] L := by
    filter_upwards [C.pull_ae F, (C.test_memLp b hg hc w).coeFn_toLp] with p hp ht
    dsimp only [L]
    rw [hp, ht, Function.comp_apply, RCLike.inner_apply, RCLike.inner_apply, smul_mul_assoc]
  rw [integral_congr_ae he]
  have hphase : C.phase = (volume.prod volume).restrict (C.U ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hphase]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hh : p.1 ∉ tsupport g := fun h => hp ⟨hs h, Set.mem_univ _⟩
  simp [L, fderiv_of_notMem_tsupport ℝ hh]

/-- A classical core can be checked without giving any weak test identities. -/
def ClassicalCore (C : PlaneChart ν) (K : Set (Graph.Jet (Lp ℂ 2 ν))) : Prop :=
  ∀ u ∈ K, C.ClassicalDerivative (C.pull u.1) (C.dx u) 1 ∧
    C.ClassicalDerivative (C.pull u.1) (C.dy u) Complex.I

theorem ClassicalCore.coreTests (h : C.ClassicalCore K) (test : ℕ → AngleL2) :
    C.CoreTests K test := by
  intro u hu k g hg hc hs
  exact ⟨(h u hu).1.by_parts (test k) hg hc hs, (h u hu).2.by_parts (test k) hg hc hs⟩

end PlaneChart

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsFiniteMeasure ν]
    [ν.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] [NeZero η]
    {r : X → ℝ} {C L : ℝ} {Z : Set X}
    (F : LocalFlow ν ψ r) (hc : QuadraticTubes ν r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x)
    {T : ℝ} [Fact (0 < T)] {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : ∀ t : ℝ, Smoothing ((F.dynamics_of_complete hc ho).flow t)
      (Cutoff.projection ν F.radius L) t R)

omit [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] in
/-- The jet membership in the smoothing hypotheses suffices to identify all
the Cartesian modes at zero time frequency. -/
theorem PlaneChart.cartesianModes_of_smoothing (D : PlaneChart ν)
    (h : D.CoreTests (M 0).core test) :
    D.CartesianModes (F.analysis hc hL ho (fun t => (M t).koopman) 0) test := by
  apply h.cartesianModes
  intro p
  let z : Jets.Input (Lp ℂ 2 ν) :=
    ⟨(M 0).S p.r p.g, (M 0).S p.r p.b, (M 0).D p.r p.g⟩
  exact ⟨z.jet R 0, z.modes_jet R 0, (M 0).membership p⟩

include hL in
/-- The normalized polygon criterion using smoothing data at every
frequency and only zero-frequency core integration by parts in the charts. -/
theorem phase_criterion_of_smoothing {Ω : Set ℂ} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) {Φ : ℝ → Phase Ω → Phase Ω}
    {P : Folding ν (phaseProbability Ω) ψ Φ} {B : Charts P η Prod.snd a} (D : B.Atlas)
    (hm : ∀ t, Measurable (Φ t)) (hZ : ν Z = 0)
    (hU : Itineraries.Unfolding F Z (Prod.snd ∘ P.fold) (fun u i => reflect (a i) u))
    (hd : DenseRange test) (hs : D.sheet.CoreTests (M 0).core test)
    (he : ∀ i, (D.side i).CoreTests (M 0).core test)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) Φ Prod.snd a β := by
  apply phase_criterion F hc hL ho (fun t => (M t).koopman) hne hb D hm hZ hU hd _ hturn
  apply Charts.Atlas.CartesianModes.packetTests
  exact ⟨PlaneChart.cartesianModes_of_smoothing F hc hL ho M D.sheet hs,
    fun i => PlaneChart.cartesianModes_of_smoothing F hc hL ho M (D.side i) (he i)⟩

include hL in
/-- On a core with differentiable spatial representatives, even the weak
test identities and choice of a dense family of angular tests are automatic. -/
theorem phase_criterion_of_classical_core {Ω : Set ℂ} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) {Φ : ℝ → Phase Ω → Phase Ω}
    {P : Folding ν (phaseProbability Ω) ψ Φ} {B : Charts P η Prod.snd a} (D : B.Atlas)
    (hm : ∀ t, Measurable (Φ t)) (hZ : ν Z = 0)
    (hU : Itineraries.Unfolding F Z (Prod.snd ∘ P.fold) (fun u i => reflect (a i) u))
    (hs : D.sheet.ClassicalCore (M 0).core)
    (he : ∀ i, (D.side i).ClassicalCore (M 0).core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) Φ Prod.snd a β := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  exact phase_criterion_of_smoothing F hc hL ho M hne hb D hm hZ hU
    (TopologicalSpace.denseRange_denseSeq AngleL2)
    (hs.coreTests _) (fun i => (he i).coreTests _) hturn

end Billiards.Polygon
