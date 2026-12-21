import Billiards.PolygonCore

/-!
# Oriented coordinates on the polygonal double

A chart records the ordinary directional derivatives along the velocity
and its positive quarter-turn. Inverting that rotation gives both Cartesian
derivatives in L². Smooth representatives are needed only in the spatial
variable, for almost every angle.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace Billiards.Polygon
open Regular

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {η : Measure Y}
    {ψ : ℝ → X → X}

namespace PlaneChart

/-- Components along the unit tangent and its positive normal. -/
def along (θ : Direction) (A B : ℂ) : ℂ :=
  (velocity θ).re • A + (velocity θ).im • B

def across (θ : Direction) (A B : ℂ) : ℂ :=
  -(velocity θ).im • A + (velocity θ).re • B

theorem along_fderiv (θ : Direction) (f : ℂ → ℂ) (x : ℂ) :
    along θ (fderiv ℝ f x 1) (fderiv ℝ f x Complex.I) = fderiv ℝ f x (velocity θ) := by
  rw [along, ← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul,
    mul_one, Complex.re_add_im]

theorem across_fderiv (θ : Direction) (f : ℂ → ℂ) (x : ℂ) :
    across θ (fderiv ℝ f x 1) (fderiv ℝ f x Complex.I) =
      fderiv ℝ f x (velocity θ * Complex.I) := by
  have h := Complex.re_add_im (velocity θ * Complex.I)
  rw [Complex.mul_I_re, Complex.mul_I_im] at h
  rw [across, ← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul,
    mul_one, h]

private theorem complex_frame (θ : Direction) (A B : ℂ) :
    along θ A B - Complex.I * across θ A B = velocity θ * (A - Complex.I * B) ∧
    along θ A B + Complex.I * across θ A B = conj (velocity θ) * (A + Complex.I * B) := by
  have hv : conj (velocity θ) = ((velocity θ).re : ℂ) - (velocity θ).im * Complex.I := by
    simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← sub_eq_add_neg] using (congrArg (starRingEnd ℂ) (Complex.re_add_im (velocity θ))).symm
  constructor
  · calc
      _ = (((velocity θ).re : ℂ) + (velocity θ).im * Complex.I) * (A - Complex.I * B) := by
        simp only [along, across, Complex.real_smul, Complex.ofReal_neg]
        linear_combination (velocity θ).im * B * Complex.I_sq
      _ = _ := by rw [Complex.re_add_im]
  · rw [hv]
    simp only [along, across, Complex.real_smul, Complex.ofReal_neg]
    linear_combination (velocity θ).im * B * Complex.I_sq

private theorem recover (θ : Direction) {A B x y : ℂ}
    (hp : (2 : ℂ)⁻¹ * (along θ A B - Complex.I * across θ A B) =
      velocity θ * ((2 : ℂ)⁻¹ * (x - Complex.I * y)))
    (hq : (2 : ℂ)⁻¹ * (along θ A B + Complex.I * across θ A B) =
      conj (velocity θ) * ((2 : ℂ)⁻¹ * (x + Complex.I * y))) :
    x = A ∧ y = B := by
  have hn : velocity θ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_velocity]; exact one_ne_zero)
  rw [(complex_frame θ A B).1, mul_left_comm] at hp
  rw [(complex_frame θ A B).2, mul_left_comm] at hq
  have he := mul_left_cancel₀ (inv_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)) (mul_left_cancel₀ hn hp)
  have he' := mul_left_cancel₀ (inv_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0))
    (mul_left_cancel₀ (show conj (velocity θ) ≠ 0 by simpa using hn) hq)
  constructor
  · linear_combination -(he + he') / 2
  · apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (he - he') / 2

variable (C : PlaneChart ν)

private theorem raise_ae (A B : Lp ℂ 2 C.phase) :
    ∀ᵐ p ∂C.phase, ((2 : ℂ)⁻¹ • (A - Complex.I • B)) p =
      (2 : ℂ)⁻¹ * (A p - Complex.I * B p) := by
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (A - Complex.I • B),
    Lp.coeFn_sub A (Complex.I • B), Lp.coeFn_smul Complex.I B] with p hp hsub hi
  simp only [hp, Pi.smul_apply, hsub, Pi.sub_apply, hi, smul_eq_mul]

private theorem lower_ae (A B : Lp ℂ 2 C.phase) :
    ∀ᵐ p ∂C.phase, ((2 : ℂ)⁻¹ • (A + Complex.I • B)) p =
      (2 : ℂ)⁻¹ * (A p + Complex.I * B p) := by
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (A + Complex.I • B),
    Lp.coeFn_add A (Complex.I • B), Lp.coeFn_smul Complex.I B] with p hp hadd hi
  simp only [hp, Pi.smul_apply, hadd, Pi.add_apply, hi, smul_eq_mul]

/-- The two directional fields determine both Cartesian derivatives.
The candidate functions need no a priori measurability or L² bound. -/
theorem derivatives_eq_ae (u : Graph.Jet (Lp ℂ 2 ν))
    {A B : ℂ × Direction → ℂ}
    (hX : ∀ᵐ p ∂C.phase, u.2.1 (C.place p) = along p.2 (A p) (B p))
    (hY : ∀ᵐ p ∂C.phase, u.2.2 (C.place p) = across p.2 (A p) (B p)) :
    ∀ᵐ p ∂C.phase, C.dx u p = A p ∧ C.dy u p = B p := by
  have hp := C.raising u
  have hq := C.lowering u
  simp only [Graph.P, map_smul, map_sub] at hp
  simp only [Graph.Q, map_smul, map_add] at hq
  filter_upwards [hp, hq, C.raise_ae (C.pull u.2.1) (C.pull u.2.2),
    C.lower_ae (C.pull u.2.1) (C.pull u.2.2), C.raise_ae (C.dx u) (C.dy u),
    C.lower_ae (C.dx u) (C.dy u), C.pull_ae u.2.1, C.pull_ae u.2.2, hX, hY] with
    p hp' hq' h₁ h₂ h₃ h₄ hx hy hX' hY'
  rw [h₁, h₃, hx, hy, Function.comp_apply, Function.comp_apply, hX', hY'] at hp'
  rw [h₂, h₄, hx, hy, Function.comp_apply, Function.comp_apply, hX', hY'] at hq'
  exact recover p.2 hp' hq'

/-- If the two Cartesian partials have already been supplied as L²
classes, the field equations identify them as classes. -/
theorem derivatives_eq (u : Graph.Jet (Lp ℂ 2 ν)) {A B : Lp ℂ 2 C.phase}
    (hX : ∀ᵐ p ∂C.phase, u.2.1 (C.place p) = along p.2 (A p) (B p))
    (hY : ∀ᵐ p ∂C.phase, u.2.2 (C.place p) = across p.2 (A p) (B p)) :
    C.dx u = A ∧ C.dy u = B := by
  have h := C.derivatives_eq_ae u hX hY
  exact ⟨Lp.ext (h.mono fun _ hp => hp.1), Lp.ext (h.mono fun _ hp => hp.2)⟩

/-- A graph triple represented in an oriented chart. The vector fields
are the tangent direction and its positive quarter-turn. The chart may
cross a seam as long as the representative is smooth in these coordinates. -/
structure Oriented (u : Graph.Jet (Lp ℂ 2 ν)) (f : Direction → ℂ → ℂ) : Prop where
  smooth : ∀ᵐ θ ∂volume, ContDiffOn ℝ ∞ (f θ) C.U
  value : ∀ᵐ p ∂C.phase, u.1 (C.place p) = f p.2 p.1
  tangent : ∀ᵐ p ∂C.phase,
    u.2.1 (C.place p) = fderiv ℝ (f p.2) p.1 (velocity p.2)
  normal : ∀ᵐ p ∂C.phase,
    u.2.2 (C.place p) = fderiv ℝ (f p.2) p.1 (velocity p.2 * Complex.I)

variable {C} {u : Graph.Jet (Lp ℂ 2 ν)} {f : Direction → ℂ → ℂ}

/-- The equivalent component formulas in terms of partial derivatives
can be supplied directly. -/
theorem Oriented.of_components
    (hs : ∀ᵐ θ ∂volume, ContDiffOn ℝ ∞ (f θ) C.U)
    (hv : ∀ᵐ p ∂C.phase, u.1 (C.place p) = f p.2 p.1)
    (hX : ∀ᵐ p ∂C.phase, u.2.1 (C.place p) =
      along p.2 (fderiv ℝ (f p.2) p.1 1) (fderiv ℝ (f p.2) p.1 Complex.I))
    (hY : ∀ᵐ p ∂C.phase, u.2.2 (C.place p) =
      across p.2 (fderiv ℝ (f p.2) p.1 1) (fderiv ℝ (f p.2) p.1 Complex.I)) :
    C.Oriented u f :=
  ⟨hs, hv, hX.mono fun _ hx => hx.trans (along_fderiv _ _ _),
    hY.mono fun _ hy => hy.trans (across_fderiv _ _ _)⟩

/-- The two graph entries can also be identified by differentiating
straight lines in the chart, with no coordinate expansion. -/
theorem Oriented.of_line_derivatives
    (hs : ∀ᵐ θ ∂volume, ContDiffOn ℝ ∞ (f θ) C.U)
    (hv : ∀ᵐ p ∂C.phase, u.1 (C.place p) = f p.2 p.1)
    (hX : ∀ᵐ p ∂C.phase, HasDerivAt
      (fun t : ℝ => f p.2 (p.1 + t • velocity p.2)) (u.2.1 (C.place p)) 0)
    (hY : ∀ᵐ p ∂C.phase, HasDerivAt
      (fun t : ℝ => f p.2 (p.1 + t • (velocity p.2 * Complex.I))) (u.2.2 (C.place p)) 0) :
    C.Oriented u f := by
  have hd : ∀ᵐ p ∂C.phase, DifferentiableAt ℝ (f p.2) p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem C.isOpen.measurableSet)]
      with p hs' hp
    exact (hs'.differentiableOn (by simp)).differentiableAt (C.isOpen.mem_nhds hp)
  refine ⟨hs, hv, ?_, ?_⟩
  · filter_upwards [hd, hX] with p hp hx
    exact HasDerivAt.unique hx (hp.hasFDerivAt.hasLineDerivAt (velocity p.2))
  · filter_upwards [hd, hY] with p hp hy
    exact HasDerivAt.unique hy (hp.hasFDerivAt.hasLineDerivAt (velocity p.2 * Complex.I))

theorem Oriented.derivatives (h : C.Oriented u f) :
    ∀ᵐ p ∂C.phase, C.dx u p = fderiv ℝ (f p.2) p.1 1 ∧
      C.dy u p = fderiv ℝ (f p.2) p.1 Complex.I := by
  apply C.derivatives_eq_ae u
  · exact h.tangent.mono fun _ hp => hp.trans (along_fderiv _ _ _).symm
  · exact h.normal.mono fun _ hp => hp.trans (across_fderiv _ _ _).symm

theorem Oriented.memLp (h : C.Oriented u f) :
    MemLp (fun p => fderiv ℝ (f p.2) p.1 1) 2 C.phase ∧
    MemLp (fun p => fderiv ℝ (f p.2) p.1 Complex.I) 2 C.phase :=
  ⟨MemLp.ae_eq (h.derivatives.mono fun _ hp => hp.1) (Lp.memLp (C.dx u)),
    MemLp.ae_eq (h.derivatives.mono fun _ hp => hp.2) (Lp.memLp (C.dy u))⟩

/-- First take a common full-measure set of angles, then use the same
smooth representative for the value and both derivatives on each slice. -/
theorem Oriented.classical (h : C.Oriented u f) :
    C.ClassicalDerivative (C.pull u.1) (C.dx u) 1 ∧
    C.ClassicalDerivative (C.pull u.1) (C.dy u) Complex.I := by
  have hp := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((C.pull_ae u.1).and (h.value.and h.derivatives)))
  constructor
  · filter_upwards [hp, h.smooth] with θ he hs
    exact ⟨f θ, fun x hx => (hs.differentiableOn (by simp) x hx).differentiableAt
      (C.isOpen.mem_nhds hx), he.mono fun _ hr => ⟨hr.1.trans hr.2.1, hr.2.2.1⟩⟩
  · filter_upwards [hp, h.smooth] with θ he hs
    exact ⟨f θ, fun x hx => (hs.differentiableOn (by simp) x hx).differentiableAt
      (C.isOpen.mem_nhds hx), he.mono fun _ hr => ⟨hr.1.trans hr.2.1, hr.2.2.2⟩⟩

/-- A smooth graph core expressed solely via the two fields X and Y. -/
def OrientedCore (C : PlaneChart ν) (K : Set (Graph.Jet (Lp ℂ 2 ν))) : Prop :=
  ∀ u ∈ K, ∃ f : Direction → ℂ → ℂ, C.Oriented u f

theorem OrientedCore.classicalCore {K : Set (Graph.Jet (Lp ℂ 2 ν))}
    (h : C.OrientedCore K) : C.ClassicalCore K := by
  intro u hu
  obtain ⟨f, hf⟩ := h u hu
  exact hf.classical

end PlaneChart

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsFiniteMeasure ν]
    [ν.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] [NeZero η]
    {r : X → ℝ} {C L : ℝ} {Z : Set X}
    (F : LocalFlow ν ψ r) (hc : QuadraticTubes ν r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x)
    {T : ℝ} [Fact (0 < T)] {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : ∀ t : ℝ, Smoothing ((F.dynamics_of_complete hc ho).flow t)
      (Cutoff.projection ν F.radius L) t R)

include hL in
/-- The normalized phase criterion with only spatial smoothness and
the usual two oriented vector fields on the zero-frequency graph core. -/
theorem phase_criterion_of_oriented_core {Ω : Set ℂ} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) {Φ : ℝ → Phase Ω → Phase Ω}
    {P : Folding ν (phaseProbability Ω) ψ Φ} {B : Charts P η Prod.snd a} (D : B.Atlas)
    (hm : ∀ t, Measurable (Φ t)) (hZ : ν Z = 0)
    (hU : Itineraries.Unfolding F Z (Prod.snd ∘ P.fold) (fun u i => reflect (a i) u))
    (hs : D.sheet.OrientedCore (M 0).core)
    (he : ∀ i, (D.side i).OrientedCore (M 0).core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) Φ Prod.snd a β :=
  phase_criterion_of_classical_core F hc hL ho M hne hb D hm hZ hU hs.classicalCore
    (fun i => (he i).classicalCore) hturn

end Billiards.Polygon
