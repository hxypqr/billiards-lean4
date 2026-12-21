import Billiards.Smoothing
import Billiards.Fourier
import Billiards.Frame
import Billiards.Schur

/-!
# Angular commutation and support for spatial smoothing

Multiplication by a tube indicator is complex linear even though the
generator arguments use a real linear cutoff. An invariant radius makes
this multiplication commute with the rotation pullbacks and therefore
with every Fourier projection. A spatial integral at fixed frame also
commutes with rotation, by Fubini applied to the chosen L² representatives.
-/

noncomputable section

open MeasureTheory Filter Real
namespace Billiards.AngularKernel
open Fourier

variable {T : ℝ} [Fact (0 < T)] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : X → ℝ}

section Equivariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An equivariant bounded complex-linear map preserves every angular mode. -/
theorem proj_commute (R : Action T H) (U : H →L[ℂ] H)
    (hU : ∀ t v, R.act t (U v) = U (R.act t v)) (j : ℤ) (v : H) :
    R.proj j (U v) = U (R.proj j v) := by
  have h (t : AddCircle T) (w : H) : R.act t (U w) = fourier 0 t • U (R.act t w) := by
    rw [fourier_zero, one_smul, hU]
  simpa only [add_zero] using R.shift R U 0 h j v

/-- The angular field of `Smoothing` follows from rotation equivariance at
each positive smoothing scale. -/
theorem angular (R : Action T H) (S : ℝ → H →L[ℂ] H)
    (hS : ∀ ε, 0 < ε → ∀ t v, R.act t (S ε v) = S ε (R.act t v)) :
    ∀ ε, 0 < ε → ∀ j v, R.proj j (S ε v) = S ε (R.proj j v) :=
  fun ε hε => proj_commute R (S ε) (hS ε hε)

end Equivariance

section Cutoff

/-- The existing tube projection considered over the complex scalars. -/
def complexProjection (μ : Measure X) (hr : Measurable r) (L ε : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ where
  toFun := Cutoff.projection μ hr L ε
  map_add' := map_add _
  map_smul' := by
    intro c u
    let P := Cutoff.projection μ hr L ε
    let B := {x | r x ≤ L * ε}
    have he (v : Lp ℂ 2 μ) : ⇑(P v) =ᵐ[μ] B.indicator v := Cutoff.projection_ae hr v
    change P (c • u) = c • P u
    apply Lp.ext
    filter_upwards [he (c • u), he u, Lp.coeFn_smul c u, Lp.coeFn_smul c (P u)]
      with x hx hu hs ht
    rw [hx, ht, Pi.smul_apply, hu]
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hs, Pi.smul_apply]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  cont := (Cutoff.projection μ hr L ε).continuous

variable (R : Action T (Lp ℂ 2 μ)) (φ : AddCircle T → X → X)
    (hp : ∀ t, MeasurePreserving (φ t) μ μ)
    (hR : ∀ t (u : Lp ℂ 2 μ), ⇑(R.act t u) =ᵐ[μ] u ∘ φ t)
    (hr : Measurable r) (hinv : ∀ t, ∀ᵐ x ∂μ, r (φ t x) = r x)

include hp hR hinv

omit [Fact (0 < T)] in
/-- Commutation on the L² classes only needs radius invariance almost
everywhere for each fixed angle separately. -/
theorem cutoff_act (L ε : ℝ) (t : AddCircle T) (u : Lp ℂ 2 μ) :
    R.act t (Cutoff.projection μ hr L ε u) = Cutoff.projection μ hr L ε (R.act t u) := by
  let P := Cutoff.projection μ hr L ε
  let B := {x | r x ≤ L * ε}
  have he (v : Lp ℂ 2 μ) : ⇑(P v) =ᵐ[μ] B.indicator v := Cutoff.projection_ae hr v
  apply Lp.ext
  filter_upwards [hR t (P u), (hp t).quasiMeasurePreserving.ae (he u),
    he (R.act t u), hR t u, hinv t] with x hx hy hz hu hi
  rw [hx, Function.comp_apply, hy, hz]
  have hb : φ t x ∈ B ↔ x ∈ B := by simp only [B, Set.mem_setOf_eq, hi]
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem (hb.mpr h), Set.indicator_of_mem h, hu, Function.comp_apply]
  · rw [Set.indicator_of_notMem (mt hb.mp h), Set.indicator_of_notMem h]

theorem cutoff_proj (L ε : ℝ) (j : ℤ) (u : Lp ℂ 2 μ) :
    R.proj j (Cutoff.projection μ hr L ε u) = Cutoff.projection μ hr L ε (R.proj j u) :=
  proj_commute R (complexProjection μ hr L ε) (cutoff_act R φ hp hR hr hinv L ε) j u

theorem cutoff_tail (L ε : ℝ) (m : ℤ) (u : Lp ℂ 2 μ) :
    R.tail m (Cutoff.projection μ hr L ε u) = Cutoff.projection μ hr L ε (R.tail m u) :=
  R.tail_commute m (complexProjection μ hr L ε) (cutoff_proj R φ hp hR hr hinv L ε) u

/-- The support field of `Smoothing` for the actual forbidden tube. -/
theorem supported (L : ℝ) :
    ∀ ε, 0 < ε → ∀ j u, Cutoff.projection μ hr L ε u = 0 →
      Cutoff.projection μ hr L ε (R.proj j u) = 0 := by
  intro ε _ j u hu
  rw [← cutoff_proj R φ hp hR hr hinv, hu, map_zero]

end Cutoff

section Pullback

variable (φ : AddCircle T → X → X) (hp : ∀ t, MeasurePreserving (φ t) μ μ)
    (hzero : ∀ᵐ x ∂μ, φ 0 x = x)
    (hadd : ∀ s t, ∀ᵐ x ∂μ, φ (s + t) x = φ s (φ t x))
    (hc : ∀ u : Lp ℂ 2 μ, Continuous fun t => Lp.compMeasurePreserving (φ t) (hp t) u)

local notation "R" => ofMeasurePreserving φ hp hzero hadd hc

theorem supported_ofMeasurePreserving (hr : Measurable r)
    (hinv : ∀ t, ∀ᵐ x ∂μ, r (φ t x) = r x) (L : ℝ) :
    ∀ ε, 0 < ε → ∀ j u, Cutoff.projection μ hr L ε u = 0 →
      Cutoff.projection μ hr L ε ((R).proj j u) = 0 :=
  supported R φ hp (ofMeasurePreserving_ae φ hp hzero hadd hc) hr hinv L

theorem angular_ofMeasurePreserving (S : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hS : ∀ ε, 0 < ε → ∀ t u,
      Lp.compMeasurePreserving (φ t) (hp t) (S ε u) =
        S ε (Lp.compMeasurePreserving (φ t) (hp t) u)) :
    ∀ ε, 0 < ε → ∀ j u, (R).proj j (S ε u) = S ε ((R).proj j u) :=
  angular R S hS

end Pullback

section Spatial

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A regularizer given by a spatial integral, without integration in the
angular variable. The real kernel can already include a target cutoff. -/
def Spatial (μ : Measure X) (ν : Measure Y) (K : ℝ → X → X → ℝ)
    (S : ℝ → Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν)) : Prop :=
  ∀ ε, 0 < ε → ∀ u, ∀ᵐ p ∂μ.prod ν,
    S ε u p = Schur.applyKernel μ (K ε) (fun y => u (y, p.2)) p.1

variable (R : Action T (Lp ℂ 2 (μ.prod ν))) (ψ : AddCircle T → Y → Y)
    (hp : ∀ t, MeasurePreserving (ψ t) ν ν)
    (hR : ∀ t (u : Lp ℂ 2 (μ.prod ν)),
      ⇑(R.act t u) =ᵐ[μ.prod ν] u ∘ Prod.map id (ψ t))
    {K : ℝ → X → X → ℝ}
    {S : ℝ → Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν)}

include hp hR

omit [Fact (0 < T)] in
/-- Use Fubini to pass the pullback identity to almost every spatial slice.
No common exceptional set for all angles or all input functions is needed. -/
theorem spatial_commute (hS : Spatial μ ν K S) (ε : ℝ) (hε : 0 < ε)
    (t : AddCircle T) (u : Lp ℂ 2 (μ.prod ν)) :
    R.act t (S ε u) = S ε (R.act t u) := by
  have ha : ∀ᵐ w ∂ν, ∀ᵐ y ∂μ, R.act t u (y, w) = u (y, ψ t w) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hR t u))
  have hb : ∀ᵐ p ∂μ.prod ν, ∀ᵐ y ∂μ, R.act t u (y, p.2) = u (y, ψ t p.2) :=
    Measure.quasiMeasurePreserving_snd.ae ha
  have ht := (MeasurePreserving.id μ).prod (hp t)
  apply Lp.ext
  filter_upwards [hR t (S ε u), ht.quasiMeasurePreserving.ae (hS ε hε u),
    hS ε hε (R.act t u), hb] with p h₁ h₂ h₃ h₄
  rw [h₁, Function.comp_apply, h₂, h₃]
  unfold Schur.applyKernel
  apply integral_congr_ae
  filter_upwards [h₄] with y hy
  rw [hy]
  rfl

theorem angular_of_spatial (hS : Spatial μ ν K S) :
    ∀ ε, 0 < ε → ∀ j u, R.proj j (S ε u) = S ε (R.proj j u) :=
  angular R S (spatial_commute R ψ hp hR hS)

end Spatial

section Stiefel

open scoped Billiards.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (f : Frame E)

/-- The forbidden tube depends on position alone on the full frame bundle. -/
theorem stiefel_supported (hr : Measurable r) (L : ℝ) :
    ∀ ε, 0 < ε → ∀ j u, Cutoff.projection (σ.prod (Frame.stiefel f))
      (hr.comp measurable_fst) L ε u = 0 →
      Cutoff.projection (σ.prod (Frame.stiefel f)) (hr.comp measurable_fst) L ε
        ((Frame.stiefelAction σ f).proj j u) = 0 :=
  supported (Frame.stiefelAction σ f) Frame.phase
    (Frame.phase_preserving σ (Frame.stiefel_rotate f)) (Frame.stiefelAction_ae σ f)
    (hr.comp measurable_fst) (fun _ => Eventually.of_forall fun _ => rfl) L

/-- Spatial kernels commute with the actual right rotations of the Stiefel fiber. -/
theorem stiefel_angular {K : ℝ → X → X → ℝ}
    {S : ℝ → Lp ℂ 2 (σ.prod (Frame.stiefel f)) →L[ℂ] Lp ℂ 2 (σ.prod (Frame.stiefel f))}
    (hS : Spatial σ (Frame.stiefel f) K S) :
    ∀ ε, 0 < ε → ∀ j u, (Frame.stiefelAction σ f).proj j (S ε u) =
      S ε ((Frame.stiefelAction σ f).proj j u) :=
  angular_of_spatial (Frame.stiefelAction σ f) Frame.rotate
    (Frame.stiefel_rotate f) (Frame.stiefelAction_ae σ f) hS

end Stiefel

end Billiards.AngularKernel
