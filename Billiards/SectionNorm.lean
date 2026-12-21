import Billiards.FrameChart
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The norm of a field of L² sections

Fubini identifies the squared norm on the product with the integral
of the squared norms of the sections.
-/

open MeasureTheory

namespace Billiards.Sections

theorem section_norm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [IsFiniteMeasure ν]
    (g : Lp ℂ 2 (μ.prod ν)) (h : Lp (Lp ℂ 2 ν) 2 μ)
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, h x y = g (x, y)) : ‖h‖ = ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg h) (norm_nonneg g)).mp
  rw [← real_inner_self_eq_norm_sq h, ← real_inner_self_eq_norm_sq g,
    L2.inner_def, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rw [integral_prod _ (Lp.memLp g).norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [← real_inner_self_eq_norm_sq (h x), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

end Billiards.Sections
