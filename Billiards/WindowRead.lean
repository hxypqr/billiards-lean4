import Billiards.PanelCore

/-! # Restriction of L² vectors to a window of the frame double -/

noncomputable section
open MeasureTheory Measure Set Filter Function

namespace Billiards.Polytope.Wall.Window

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n} {f : Frame E}
    (B : Window W f) (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)

/-- Read in the window coordinates and extend by zero. The normalization
of the doubled measure gives the bound √(2 vol(int Ω)). -/
def restrictL2 : Lp ℂ 2 (W.measure f) →L[ℂ] Lp ℂ 2 ((volume : Measure E).prod (Frame.stiefel f)) := by
  let F (g : Lp ℂ 2 (W.measure f)) := (B.value_memLp hne hb g).toLp (B.value g)
  have he (g : Lp ℂ 2 (W.measure f)) :
      ⇑(F g) =ᵐ[volume.prod (Frame.stiefel f)] B.value g :=
    (B.value_memLp hne hb g).coeFn_toLp
  let L : Lp ℂ 2 (W.measure f) →ₗ[ℂ] Lp ℂ 2 ((volume : Measure E).prod (Frame.stiefel f)) :=
    { toFun := F
      map_add' := by
        intro g k
        apply Lp.ext
        filter_upwards [he (g + k), B.value_congr hne hb (Lp.coeFn_add g k),
          Lp.coeFn_add (F g) (F k), he g, he k] with z hs ha ht hg hk
        rw [hs, ha, ht, Pi.add_apply, hg, hk]
        by_cases hz : z ∈ B.U ×ˢ univ
        · simp only [value, Set.indicator_of_mem hz, comp_apply, Pi.add_apply]
        · simp only [value, Set.indicator_of_notMem hz, add_zero]
      map_smul' := by
        intro c g
        change F (c • g) = c • F g
        apply Lp.ext
        filter_upwards [he (c • g), B.value_congr hne hb (Lp.coeFn_smul c g),
          Lp.coeFn_smul c (F g), he g] with z hs ha ht hg
        rw [hs, ha, ht, Pi.smul_apply, hg]
        by_cases hz : z ∈ B.U ×ˢ univ
        · simp only [value, Set.indicator_of_mem hz, comp_apply, Pi.smul_apply]
        · simp only [value, Set.indicator_of_notMem hz, smul_zero] }
  refine L.mkContinuous (Real.sqrt (2 * volume (interior Ω)).toReal) fun g => ?_
  change ‖F g‖ ≤ Real.sqrt (2 * volume (interior Ω)).toReal * ‖g‖
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hsq : ‖F g‖ ^ 2 = ∫ z, ‖B.value g z‖ ^ 2 ∂volume.prod (Frame.stiefel f) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he g] with z hz
    rw [hz, real_inner_self_eq_norm_sq]
  rw [hsq, B.value_energy hne hb, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => sq_nonneg _) (Lp.memLp g).norm.integrable_sq)
    ENNReal.toReal_nonneg

theorem restrictL2_ae (g : Lp ℂ 2 (W.measure f)) :
    ⇑(B.restrictL2 hne hb g) =ᵐ[volume.prod (Frame.stiefel f)] B.value g :=
  (B.value_memLp hne hb g).coeFn_toLp

end Billiards.Polytope.Wall.Window
