import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Cutting away trajectories that come near singularities

The grid argument preceding the time averages in both billiards papers.
We allow the radius estimate along trajectories to hold only almost everywhere.
A finite measurable superset of the bad trajectories, modulo null sets, suffices
for the cutoff. This avoids any measurability assumption for an uncountable union.
-/

noncomputable section

namespace Billiards.Grid

open Filter Topology MeasureTheory
open scoped ENNReal

variable {X : Type*}
variable {φ : ℝ → X → X} {r : X → ℝ} {L ε T C s : ℝ}

/-- Orbits that visit the smaller tube at any time in the interval. -/
def bad (φ : ℝ → X → X) (r : X → ℝ) (L ε T : ℝ) : Set X :=
  {x | ∃ t ∈ Set.Icc 0 T, r (φ t x) ≤ L * ε}

/-- The larger tube sampled on the mesh of step ε, including time zero. -/
def meshBad (φ : ℝ → X → X) (r : X → ℝ) (L ε T : ℝ) : Set X :=
  ⋃ n ∈ Finset.range (⌊T / ε⌋₊ + 1),
    φ (n * ε) ⁻¹' {x | r x ≤ (L + 1) * ε}

/-- Every visit to the smaller tube is visible at the preceding grid time. -/
theorem bad_subset_mesh (hε : 0 < ε) {x : X}
    (hlip : ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hx : x ∈ bad φ r L ε T) : x ∈ meshBad φ r L ε T := by
  obtain ⟨t, ⟨ht, htT⟩, hclose⟩ := hx
  let n := ⌊t / ε⌋₊
  have hn : n ≤ ⌊T / ε⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right htT hε.le)
  have hleft : (n : ℝ) * ε ≤ t :=
    (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht hε.le))
  have hright : t < ((n : ℝ) + 1) * ε :=
    (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), ?_⟩
  change r (φ (n * ε) x) ≤ (L + 1) * ε
  have hd := (abs_le.mp (hlip (n * ε) t)).2
  rw [abs_of_nonpos (sub_nonpos.mpr hleft)] at hd
  linarith only [hd, hclose, hright]

variable [MeasurableSpace X] {μ : Measure X}

theorem measurableSet_meshBad (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r) :
    MeasurableSet (meshBad φ r L ε T) := by
  unfold meshBad
  exact Finset.measurableSet_biUnion _ (fun n _ =>
    (hp _).measurable (measurableSet_le hr measurable_const))

/-- The covering cost is the number of grid points times the one-time tube mass. -/
theorem measure_meshBad (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (htube : μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2)) :
    μ (meshBad φ r L ε T) ≤
      ENNReal.ofReal (((⌊T / ε⌋₊ + 1 : ℕ) : ℝ) * (C * ε ^ 2)) := by
  let I := Finset.range (⌊T / ε⌋₊ + 1)
  let A := {x | r x ≤ (L + 1) * ε}
  have hA : MeasurableSet A := measurableSet_le hr measurable_const
  calc
    _ ≤ ∑ n ∈ I, μ (φ (n * ε) ⁻¹' A) :=
      measure_biUnion_finset_le I (fun n => φ (n * ε) ⁻¹' A)
    _ ≤ I.card • ENNReal.ofReal (C * ε ^ 2) := by
      apply Finset.sum_le_card_nsmul
      intro n _
      rw [(hp _).measure_preimage hA.nullMeasurableSet]
      exact htube
    _ = _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]
      simp only [I, Finset.card_range]

/-- At the time horizon s/ε the grid cost is at most 2Cs, uniformly for 0 < ε < s < 1. -/
theorem measure_meshBad_le (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hC : 0 ≤ C) (hε : 0 < ε) (hεs : ε < s) (hs : s < 1)
    (htube : μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2)) :
    μ (meshBad φ r L ε (s / ε)) ≤ ENNReal.ofReal (2 * C * s) := by
  refine (measure_meshBad hp hr htube).trans (ENNReal.ofReal_le_ofReal ?_)
  have hnum := Nat.floor_le (show 0 ≤ s / ε / ε from
    div_nonneg (div_nonneg (hε.trans hεs).le hε.le) hε.le)
  have hmain := (le_div_iff₀ hε).mp ((le_div_iff₀ hε).mp hnum)
  have hsquare : ε ^ 2 ≤ s := by
    rw [sq]
    exact (mul_le_of_le_one_right hε.le (hεs.trans hs).le).trans hεs.le
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hmain hC, mul_le_mul_of_nonneg_left hsquare hC]

/-- The continuous-time bad set satisfies the same outer measure bound. -/
theorem measure_bad_le (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C) (hε : 0 < ε) (hεs : ε < s) (hs : s < 1)
    (htube : μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2)) :
    μ (bad φ r L ε (s / ε)) ≤ ENNReal.ofReal (2 * C * s) := by
  refine le_trans (measure_mono_ae ?_) (measure_meshBad_le hp hr hC hε hεs hs htube)
  exact hlip.mono (fun _ hx => bad_subset_mesh hε hx)

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

/-- The L² norm of the restriction is uniformly small on all sets of small measure. -/
theorem small_L2_mass (hf : MemLp f 2 μ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ A : Set X, MeasurableSet A → μ A < δ → eLpNorm (A.indicator f) 2 μ < η := by
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by norm_num) (by norm_num) hf.eLpNorm_lt_top
  have hη' := ENNReal.rpow_pos_of_nonneg hη (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨δ, hδ, hmass⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin.ne hη'.ne'
  refine ⟨δ, hδ, fun A hA hsmall => ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h := ENNReal.rpow_lt_rpow (hmass A hsmall) (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h
  norm_num at h ⊢
  exact h

/-- Absolute continuity modulus for the L² mass. -/
def massModulus (μ : Measure X) (f : X → E) (h : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ A : Set X, ⨆ (_ : MeasurableSet A), ⨆ (_ : μ A ≤ h), eLpNorm (A.indicator f) 2 μ

theorem massModulus_tendsto (hf : MemLp f 2 μ) :
    Tendsto (massModulus μ f) (𝓝 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro η hη
  obtain ⟨η', hη', hlt⟩ := exists_between hη
  obtain ⟨δ, hδ, hmass⟩ := small_L2_mass hf hη'
  filter_upwards [gt_mem_nhds hδ] with h hh
  refine lt_of_le_of_lt ?_ hlt
  exact iSup_le (fun A => iSup_le (fun hA => iSup_le (fun hm =>
    (hmass A hA (lt_of_le_of_lt hm hh)).le)))

/-- The error bound at the natural orbit scale tends to zero with s. -/
theorem scaled_modulus_tendsto (hf : MemLp f 2 μ) (C : ℝ) :
    Tendsto (fun s : ℝ => massModulus μ f (ENNReal.ofReal (2 * C * s))) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => ENNReal.ofReal (2 * C * s)) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).const_mul (2 * C))
  exact (massModulus_tendsto hf).comp h

/-- Remove a measurable envelope of the bad trajectories. Every surviving
point is good throughout the interval, including the two endpoints. -/
theorem exists_cutoff (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C) (hε : 0 < ε) (hεs : ε < s) (hs : s < 1)
    (htube : μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    (hf : MemLp f 2 μ) :
    ∃ g : X → E, MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ eLpNorm f 2 μ ∧
      eLpNorm (g - f) 2 μ ≤ massModulus μ f (ENNReal.ofReal (2 * C * s)) ∧
      ∀ x, g x ≠ 0 → ∀ t ∈ Set.Icc 0 (s / ε), L * ε < r (φ t x) := by
  let A := toMeasurable μ (bad φ r L ε (s / ε))
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hm : μ A ≤ ENNReal.ofReal (2 * C * s) := by
    unfold A
    rw [measure_toMeasurable]
    exact measure_bad_le hp hr hlip hC hε hεs hs htube
  refine ⟨Aᶜ.indicator f, hf.indicator hA.compl, eLpNorm_indicator_le f, ?_, ?_⟩
  · rw [eLpNorm_sub_comm, Set.indicator_compl, sub_sub_cancel]
    exact le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hm le_rfl))
  · intro x hx t ht
    by_contra! hclose
    have hbad : x ∈ bad φ r L ε (s / ε) := ⟨t, ht, hclose⟩
    have hxA : x ∈ A := subset_toMeasurable μ _ hbad
    exact hx (Set.indicator_of_notMem (show x ∉ Aᶜ from fun h => h hxA) f)

/-- Uniformity in ε matters here. The cutoff cost is small before the orbit
length tends to infinity at fixed s, without any boundedness of the L² input. -/
theorem uniform_cutoff (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C) (hf : MemLp f 2 μ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < s →
      μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2) →
      ∃ g : X → E, MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ eLpNorm f 2 μ ∧
        eLpNorm (g - f) 2 μ < η ∧
        ∀ x, g x ≠ 0 → ∀ t ∈ Set.Icc 0 (s / ε), L * ε < r (φ t x) := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [(scaled_modulus_tendsto hf C).eventually_lt_const hη,
    gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hsmall hs
  intro ε hε hεs htube
  obtain ⟨g, hg, hnorm, hcost, hgood⟩ := exists_cutoff hp hr hlip hC hε hεs hs htube hf
  exact ⟨g, hg, hnorm, hcost.trans_lt hsmall, hgood⟩

theorem massModulus_le (μ : Measure X) (f : X → E) (h : ℝ≥0∞) :
    massModulus μ f h ≤ eLpNorm f 2 μ :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => eLpNorm_indicator_le f

theorem scaled_modulus_toReal_tendsto (F : Lp E 2 μ) (C : ℝ) :
    Tendsto (fun s : ℝ => (massModulus μ F (ENNReal.ofReal (2 * C * s))).toReal)
      (𝓝 0) (𝓝 0) := by
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).comp
      (scaled_modulus_tendsto (Lp.memLp F) C)

/-- The cutoff as an L² vector, with a single conull set on which every
surviving trajectory stays outside the forbidden tube for the entire interval. -/
theorem exists_cutoff_Lp (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C) (hε : 0 < ε) (hεs : ε < s) (hs : s < 1)
    (htube : μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    (F : Lp E 2 μ) :
    ∃ a : Lp E 2 μ, ‖a‖ ≤ ‖F‖ ∧
      ‖a - F‖ ≤ (massModulus μ F (ENNReal.ofReal (2 * C * s))).toReal ∧
      ∀ᵐ x ∂μ, a x ≠ 0 → ∀ t ∈ Set.Icc 0 (s / ε), L * ε < r (φ t x) := by
  obtain ⟨g, hg, hnorm, herr, hgood⟩ := exists_cutoff hp hr hlip hC hε hεs hs htube (Lp.memLp F)
  have hfin := (Lp.memLp F).eLpNorm_lt_top
  refine ⟨hg.toLp g, ?_, ?_, ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def F]
    exact ENNReal.toReal_mono hfin.ne hnorm
  · have hd := hg.toLp_sub (Lp.memLp F)
    rw [Lp.toLp_coeFn] at hd
    rw [← hd, Lp.norm_toLp]
    exact ENNReal.toReal_mono (lt_of_le_of_lt (massModulus_le μ F _) hfin).ne herr
  · filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    exact hgood x

end Billiards.Grid
