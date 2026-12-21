import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Ring

/-!
# Twisted time averages

Write `A t` for the twisted backward evolution. The eigenvector is then a
fixed vector, and the forward covariant derivative is the derivative of
`h ↦ A (-h) g` at zero. The proofs work on the underlying real Banach space,
including the case of complex L². Support is tested by a continuous linear
map, for instance multiplication by the indicator of the forbidden set.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace Billiards.Averages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strongly continuous group of contractions. -/
structure Flow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  op : ℝ → E →L[ℝ] E
  zero : ∀ x, op 0 x = x
  add : ∀ s t x, op (s + t) x = op s (op t x)
  cont : ∀ x, Continuous (fun t => op t x)
  contract : ∀ t x, ‖op t x‖ ≤ ‖x‖

namespace Flow

variable (A : Flow E) {T : ℝ} {a f : E}

/-- Bochner average of a truncated vector. -/
def average (T : ℝ) (a : E) : E :=
  T⁻¹ • (∫ t in (0 : ℝ)..T, A.op t a)

/-- Endpoint difference in the forward convention. -/
def defect (T : ℝ) (a : E) : E :=
  T⁻¹ • (a - A.op T a)

theorem norm_average_le (hT : 0 < T) (a : E) : ‖A.average T a‖ ≤ ‖a‖ := by
  unfold average
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  calc
    _ ≤ T⁻¹ * (‖a‖ * |T - 0|) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => A.contract t a))
        (inv_nonneg.mpr hT.le)
    _ = _ := by
      rw [sub_zero, abs_of_pos hT, mul_comm ‖a‖ T, inv_mul_cancel_left₀ hT.ne']

theorem norm_defect_le (hT : 0 < T) (hf : ∀ t, A.op t f = f) (a : E) :
    ‖A.defect T a‖ ≤ T⁻¹ * (2 * ‖a - f‖) := by
  unfold defect
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
  calc
    _ = ‖(a - f) - A.op T (a - f)‖ := by
      rw [map_sub, hf T, sub_sub_sub_cancel_right]
    _ ≤ ‖a - f‖ + ‖A.op T (a - f)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl (A.contract T _)

variable [CompleteSpace E]

theorem norm_average_sub_le (hT : 0 < T) (hf : ∀ t, A.op t f = f) (a : E) :
    ‖A.average T a - f‖ ≤ ‖a - f‖ := by
  have heq : A.average T a - f = A.average T (a - f) := by
    unfold average
    simp only [map_sub, hf]
    rw [intervalIntegral.integral_sub ((A.cont a).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      smul_sub, inv_smul_smul₀ hT.ne']
  rw [heq]
  exact A.norm_average_le hT _

theorem support_average (hT : 0 < T) (P : E →L[ℝ] E)
    (hsupp : ∀ t ∈ Set.Icc 0 T, P (A.op t a) = 0) :
    P (A.average T a) = 0 := by
  unfold average
  rw [map_smul, ← P.intervalIntegral_comp_comm ((A.cont a).intervalIntegrable _ _)]
  have h : Set.EqOn (fun t => P (A.op t a)) (fun _ => (0 : E)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    exact hsupp
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero, smul_zero]

/-- Translation converts the action on the average to moving endpoints. -/
theorem translate_average (T h : ℝ) (a : E) :
    A.op (-h) (A.average T a) =
      T⁻¹ • ((∫ t in (0 : ℝ)..T - h, A.op t a) - (∫ t in (0 : ℝ)..-h, A.op t a)) := by
  unfold average
  rw [map_smul, ← (A.op (-h)).intervalIntegral_comp_comm ((A.cont a).intervalIntegrable _ _)]
  simp only [← A.add]
  rw [intervalIntegral.integral_comp_add_left (fun t => A.op t a), add_zero, add_comm (-h) T,
      ← sub_eq_add_neg]
  congr 1
  exact (eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((A.cont a).intervalIntegrable _ _) ((A.cont a).intervalIntegrable _ _)))

/-- Only the endpoints are differentiated. No domain hypothesis on `a` is needed. -/
theorem hasDerivAt_average (T : ℝ) (a : E) :
    HasDerivAt (fun h => A.op (-h) (A.average T a)) (A.defect T a) 0 := by
  have d (b : ℝ) :
      HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, A.op t a) (A.op b a) b :=
    intervalIntegral.integral_hasDerivAt_right ((A.cont a).intervalIntegrable _ _)
      ((A.cont a).stronglyMeasurableAtFilter _ _) (A.cont a).continuousAt
  have d₁ := (d (T - 0)).scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub T)
  have d₂ := (d (0 - 0)).scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub 0)
  simp only [sub_zero, zero_sub, A.zero, neg_one_smul, Function.comp_def] at d₁ d₂
  simp only [A.translate_average, defect]
  simpa only [Pi.smul_def, Pi.sub_apply, neg_sub_neg] using (d₁.sub d₂).const_smul T⁻¹

/-- The support, norm and first-order bounds required at one scale. -/
def Critical (P : E →L[ℝ] E) (ε M C : ℝ) (g : E) : Prop :=
  P g = 0 ∧ ‖g‖ ≤ M ∧
    ∃ d : E, HasDerivAt (fun h => A.op (-h) g) d 0 ∧ ‖d‖ ≤ C * ε

/-- The estimates for the good approximant at time horizon `s / ε`. -/
theorem good_average {s ε ω : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hf : ∀ t, A.op t f = f) (P : E →L[ℝ] E)
    (ha : ‖a‖ ≤ ‖f‖) (hclose : ‖a - f‖ ≤ ω)
    (hsupp : ∀ t ∈ Set.Icc 0 (s / ε), P (A.op t a) = 0) :
    A.Critical P ε ‖f‖ (2 * s⁻¹ * ω) (A.average (s / ε) a) ∧
      ‖A.average (s / ε) a - f‖ ≤ ω := by
  have hT := div_pos hs hε
  refine ⟨⟨A.support_average hT P hsupp, (A.norm_average_le hT a).trans ha,
    A.defect (s / ε) a, A.hasDerivAt_average _ _, ?_⟩,
    (A.norm_average_sub_le hT hf a).trans hclose⟩
  calc
    _ ≤ (s / ε)⁻¹ * (2 * ‖a - f‖) := A.norm_defect_le hT hf a
    _ ≤ (s / ε)⁻¹ * (2 * ω) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hclose (by norm_num)) (inv_nonneg.mpr hT.le)
    _ = _ := by rw [inv_div, div_eq_mul_inv]; ring

end Flow

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence on a real Hilbert space tested by scalar products. -/
def WeakLimit (g : ℕ → H) (w : H) : Prop :=
  ∀ v : H, Tendsto (fun n => inner ℝ (g n) v) atTop (𝓝 (inner ℝ w v))

/-- Closed norm balls remain closed under weak convergence. -/
theorem WeakLimit.norm_sub_le {g : ℕ → H} {w f : H} {r : ℝ}
    (hw : WeakLimit g w) (hr : ∀ n, ‖g n - f‖ ≤ r) :
    ‖w - f‖ ≤ r := by
  by_cases he : w - f = 0
  · rw [he, norm_zero]
    exact (norm_nonneg _).trans (hr 0)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  rw [← real_inner_self_eq_norm_mul_norm]
  have hlim : Tendsto (fun n => inner ℝ (g n - f) (w - f)) atTop
      (𝓝 (inner ℝ (w - f) (w - f))) := by
    simpa only [inner_sub_left] using
      (hw (w - f)).sub (tendsto_const_nhds (x := inner ℝ f (w - f)))
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  calc
    _ ≤ ‖inner ℝ (g n - f) (w - f)‖ := le_abs_self _
    _ ≤ ‖g n - f‖ * ‖w - f‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hr n) (norm_nonneg _)

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Sequential weak compactness via the Riesz identification and Banach–Alaoglu. -/
theorem weak_subsequence {g : ℕ → H} {M : ℝ} (h : ∀ n, ‖g n‖ ≤ M) :
    ∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakLimit (g ∘ φ) w := by
  let F : ℕ → WeakDual ℝ H := fun n =>
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H (g n))
  have hb : ∀ n, F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    simpa only [F, LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using h n
  obtain ⟨ℓ, _, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ H 0 M).subseq_of_frequently_in
      (Eventually.of_forall hb).frequently
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ℓ), φ, hφ, ?_⟩
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous v).tendsto ℓ).comp hlim

variable (A : Flow H) (P : ℝ → H →L[ℝ] H)

/-- Geometric cutoff input at a fixed macroscopic scale. The three conditions
refer only to the original truncated vector and its propagated supports. -/
def Cutoffs (f : H) (s ω : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a : H, ‖a‖ ≤ ‖f‖ ∧ ‖a - f‖ ≤ ω ∧
    ∀ t ∈ Set.Icc 0 (s / ε), P ε (A.op t a) = 0

/-- The geometric rigidity input for critical sequences. The constant `C`
is uniform along the sequence but can differ between sequences. -/
def CriticalRigidity (S : Set H) : Prop :=
  ∀ (ε : ℕ → ℝ) (g : ℕ → H) (w : H) (M C : ℝ),
    Tendsto ε atTop (𝓝[>] (0 : ℝ)) →
    (∀ n, A.Critical (P (ε n)) (ε n) M C (g n)) →
    WeakLimit g w → w ∈ S

/-- For fixed `s`, construct an entire sequence of good averages and a
weakly convergent subsequence, retaining the quantitative error bound. -/
theorem critical_sequence {f : H} {s ω : ℝ} (hs : 0 < s) (hf : ∀ t, A.op t f = f)
    (hcut : Cutoffs A P f s ω) :
    ∃ (ε : ℕ → ℝ) (g : ℕ → H) (w : H),
      Tendsto ε atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ n, A.Critical (P (ε n)) (ε n) ‖f‖ (2 * s⁻¹ * ω) (g n)) ∧
      WeakLimit g w ∧ ‖w - f‖ ≤ ω := by
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[>] (0 : ℝ))
  have hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ x : H,
      A.Critical (P r) r ‖f‖ (2 * s⁻¹ * ω) x ∧ ‖x - f‖ ≤ ω := by
    filter_upwards [eventually_mem_nhdsWithin, hcut] with r hr h
    obtain ⟨a, ha, hc, hp⟩ := h
    exact ⟨_, A.good_average hs hr hf (P r) ha hc hp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually hgood)
  have havg := fun n : ℕ => hN (n + N) (Nat.le_add_left N n)
  choose g hg using havg
  obtain ⟨w, φ, hφ, hw⟩ := weak_subsequence (g := g) (M := ‖f‖) fun n => (hg n).1.2.1
  exact ⟨(fun n => u (n + N)) ∘ φ, g ∘ φ, w,
    (hu.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
    fun n => (hg (φ n)).1, hw, hw.norm_sub_le fun n => (hg (φ n)).2⟩

/-- Send `ε` to zero before `s`. No uniform bound on `ω s / s` is needed. -/
theorem mem_of_cutoffs {S : Set H} (hS : IsClosed S) (hrig : CriticalRigidity A P S)
    {f : H} (hf : ∀ t, A.op t f = f) {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hcut : ∀ᶠ s in 𝓝[>] (0 : ℝ), Cutoffs A P f s (ω s)) :
    f ∈ S := by
  apply hS.closure_subset
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨s, hs, hc, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (hcut.and (hω.eventually_lt_const hδ))).exists
  obtain ⟨ε, g, w, hε, hg, hw, hclose⟩ := critical_sequence A P hs hf hc
  exact ⟨w, hrig ε g w _ _ hε hg hw, by
    rw [dist_comm, dist_eq_norm]
    exact hclose.trans_lt hsmall⟩

/-- Nonzero-frequency application when all critical weak limits vanish. -/
theorem eq_zero_of_cutoffs (hrig : CriticalRigidity A P {0})
    {f : H} (hf : ∀ t, A.op t f = f) {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hcut : ∀ᶠ s in 𝓝[>] (0 : ℝ), Cutoffs A P f s (ω s)) :
    f = 0 :=
  mem_of_cutoffs A P isClosed_singleton hrig hf hω hcut

end Hilbert

theorem WeakLimit.subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : ℕ → H} {w : H} (hw : WeakLimit g w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakLimit (g ∘ φ) w :=
  fun v => (hw v).comp hφ.tendsto_atTop

section Complex

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

local instance realHilbert : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

/-- Testing against both `v` and `-i v` recovers the full complex weak limit. -/
theorem complex_inner_tendsto {g : ℕ → K} {w : K} (hw : WeakLimit g w) (v : K) :
    Tendsto (fun n => inner ℂ (g n) v) atTop (𝓝 (inner ℂ w v)) := by
  have hr : Tendsto (fun n => (inner ℂ (g n) v).re) atTop (𝓝 (inner ℂ w v).re) := hw v
  have hi : Tendsto (fun n => (inner ℂ (g n) v).im) atTop (𝓝 (inner ℂ w v).im) := by
    have h := hw ((-Complex.I) • v)
    change Tendsto (fun n => (inner ℂ (g n) ((-Complex.I) • v)).re) atTop
      (𝓝 (inner ℂ w ((-Complex.I) • v)).re) at h
    simpa [inner_smul_right, Complex.mul_re] using h
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp hr
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp hi
  simpa only [Function.comp_def, Complex.re_add_im] using
    h₁.add (h₂.mul (tendsto_const_nhds (x := Complex.I)))

end Complex


end Billiards.Averages



