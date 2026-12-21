import Billiards.SectionExistence
import Billiards.SectionNorm
import Billiards.WindowRead

/-! # Reading frame-double windows as fields of angular L² classes -/

noncomputable section
open MeasureTheory Measure Filter
open Billiards.Sections

namespace Billiards.Polytope.Wall.Window

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n} {f : Frame E}

/-- Taking angular sections is a linear isometry. Each equality first
holds for almost every base point, then in the fiber over that point. -/
private def angularSections (f : Frame E) :
    Lp ℂ 2 ((volume : Measure E).prod (Frame.stiefel f)) →ₗᵢ[ℂ]
      Lp (Frame.Fiber f) 2 (volume : Measure E) := by
  let S (g : Lp ℂ 2 ((volume : Measure E).prod (Frame.stiefel f))) :=
    Classical.choose (exists_section g)
  have he (g : Lp ℂ 2 ((volume : Measure E).prod (Frame.stiefel f))) :
      ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel f, S g x k = g (x, k) :=
    Classical.choose_spec (exists_section g)
  refine
    { toFun := S
      map_add' := ?_
      map_smul' := ?_
      norm_map' := fun g => section_norm g (S g) (he g) }
  · intro g h
    apply Lp.ext
    filter_upwards [he (g + h), he g, he h, Lp.coeFn_add (S g) (S h),
      ae_ae_of_ae_prod (Lp.coeFn_add g h)] with x hs hg hh ha hab
    rw [ha, Pi.add_apply]
    apply Lp.ext
    filter_upwards [hs, hg, hh, hab, Lp.coeFn_add (S g x) (S h x)] with k h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃]
  · intro c g
    change S (c • g) = c • S g
    apply Lp.ext
    filter_upwards [he (c • g), he g, Lp.coeFn_smul c (S g),
      ae_ae_of_ae_prod (Lp.coeFn_smul c g)] with x hs hg ha hab
    rw [ha, Pi.smul_apply]
    apply Lp.ext
    filter_upwards [hs, hg, hab, Lp.coeFn_smul c (S g x)] with k h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂]

variable (B : Window W f) (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)

/-- Restrict to the measured window, extend by zero, and take angular sections. -/
def read : Lp ℂ 2 (W.measure f) →L[ℂ] Lp (Frame.Fiber f) 2 (volume : Measure E) :=
  (angularSections f).toContinuousLinearMap.comp (B.restrictL2 hne hb)

theorem read_ae (g : Lp ℂ 2 (W.measure f)) :
    ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel f, B.read hne hb g x k = B.value g (x, k) := by
  have he : ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel f,
      B.read hne hb g x k = B.restrictL2 hne hb g (x, k) :=
    Classical.choose_spec (exists_section (B.restrictL2 hne hb g))
  filter_upwards [he, ae_ae_of_ae_prod (B.restrictL2_ae hne hb g)] with x hx hy
  filter_upwards [hx, hy] with k h₁ h₂
  exact h₁.trans h₂

end Billiards.Polytope.Wall.Window
