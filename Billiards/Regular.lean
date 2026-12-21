import Billiards.Koopman
import Mathlib.Tactic.Linarith
import Billiards.Tubes

/-!
# Removing the singular trajectories of a local flow

Only the part of each time map on its survival domain has a measure bound.
An exit in either time direction forces a surviving visit to a thin tube at
a mesh time. Quadratic tube volume then yields a single invariant conull set
on which every real time is defined.
-/

noncomputable section
open MeasureTheory Filter Topology Set

namespace Billiards.Regular

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : ℝ → X → X} {r : X → ℝ} {C h T σ : ℝ}


/-- The maps are measurable extensions, with no dynamical conditions on their
values off the domains. A finite exit forces the radius to approach zero. -/
structure LocalFlow (μ : Measure X) (φ : ℝ → X → X) (r : X → ℝ) where
  dom : ℝ → Set X
  domain_zero : ∀ x, x ∈ dom 0
  zero : ∀ x, φ 0 x = x
  segment : ∀ {x t u}, x ∈ dom t → u ∈ uIcc (0 : ℝ) t → x ∈ dom u
  shift : ∀ {x} s t, x ∈ dom t → (φ t x ∈ dom s ↔ x ∈ dom (s + t))
  add : ∀ {x} s t, x ∈ dom t → x ∈ dom (s + t) → φ (s + t) x = φ s (φ t x)
  measurable : ∀ t, Measurable (φ t)
  measurable_dom : ∀ t, MeasurableSet (dom t)
  radius : Measurable r
  control : ∀ t (A : Set X), MeasurableSet A → μ (dom t ∩ φ t ⁻¹' A) ≤ μ A
  lip : ∀ {x} t u, x ∈ dom t → x ∈ dom u → |r (φ t x) - r (φ u x)| ≤ |t - u|
  approaches : ∀ {x t}, x ∉ dom t → ∀ δ : ℝ, 0 < δ →
    ∃ u, x ∈ dom u ∧ |u| ≤ |t| ∧ r (φ u x) < δ

/-- Small positive tubes around the singular locus have quadratic mass. -/
def QuadraticTubes (μ : Measure X) (r : X → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), μ {x | r x ≤ h} ≤ ENNReal.ofReal (C * h ^ 2)

/-- A fixed positive tube scale suffices. -/
theorem quadratic_of_bound {R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ h : ℝ, 0 ≤ h → h ≤ R → μ {x | r x ≤ h} ≤ ENNReal.ofReal (C * h ^ 2)) :
    QuadraticTubes μ r C := by
  refine ⟨hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with h hh hr
  exact hb h (le_of_lt hh) (le_of_lt hr)

/-- On the unit tangent bundle, finitely many polar charts with angle
parameters β give the required quadratic bound for any direction law. -/
theorem quadratic_of_cones {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hr : Measurable r)
    {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    {p : ι → ℝ × ℝ → X} (hp : ∀ i, Measurable (p i))
    {R : ℝ} (hR : 0 < R)
    (hrad : ∀ i, ∀ᵐ z ∂(Tubes.coneArea (β i)).restrict {z | z.2 ≤ R}, r (p i z) = z.2)
    (hcov : μ.restrict {x | r x ≤ R} ≤
      Measure.sum fun i => ((Tubes.coneArea (β i)).restrict {z | z.2 ≤ R}).map (p i))
    {a : ℝ} (ha : 0 ≤ a) :
    QuadraticTubes ((ENNReal.ofReal a • μ).prod ν) (fun z => r z.1) (a * ∑ i, β i / 2) := by
  refine quadratic_of_bound (mul_nonneg ha (Finset.sum_nonneg fun i _ =>
    div_nonneg (hβ i) zero_le_two)) hR fun h h₀ h₁ => ?_
  exact Tubes.phase_tube hr (Tubes.cone_tube hr hβ hp hrad hcov h₀ h₁) ha

namespace LocalFlow

variable (F : LocalFlow μ φ r)

/-- Continuation up to any time strictly shorter than the starting radius. -/
theorem short {x : X} {u : ℝ} (hh : |u| < r x) : x ∈ F.dom u := by
  by_contra hn
  obtain ⟨s, hs, hsu, hr⟩ := F.approaches hn (r x - |u|) (sub_pos.mpr hh)
  have h := (abs_le.mp (F.lip 0 s (F.domain_zero x) hs)).2
  rw [F.zero, zero_sub, abs_neg] at h
  linarith

/-- Initial points whose trajectory fails to survive the indicated interval. -/
def lost (σ T : ℝ) : Set X := {x | ∃ t ∈ Icc 0 T, x ∉ F.dom (σ * t)}

/-- Sample the tube only at times when the orbit still exists. -/
def mesh (σ h T : ℝ) : Set X :=
  ⋃ n ∈ Finset.range (⌊T / h⌋₊ + 1),
    F.dom (σ * (n * h)) ∩ φ (σ * (n * h)) ⁻¹' {x | r x ≤ h}

/-- Induction across safe mesh points, followed by the last fractional step.
The sign is +1 or −1. An exit exactly at a mesh time is included. -/
theorem lost_subset_mesh (hσ : |σ| = 1) (hh : 0 < h) :
    F.lost σ T ⊆ F.mesh σ h T := by
  rintro x ⟨t, ⟨ht, htT⟩, hbad⟩
  by_contra hx
  have safe (n : ℕ) (hn : n ≤ ⌊T / h⌋₊) (hd : x ∈ F.dom (σ * (n * h))) :
      h < r (φ (σ * (n * h)) x) := by
    by_contra! hl
    exact hx (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hd, hl⟩)
  have survive (n : ℕ) (hn : n ≤ ⌊T / h⌋₊) : x ∈ F.dom (σ * (n * h)) := by
    induction n with
    | zero => simpa using F.domain_zero x
    | succ n ih =>
      have hn' := (Nat.le_succ n).trans hn
      have hd := ih hn'
      have hs : |σ * h| < r (φ (σ * (n * h)) x) := by
        rw [abs_mul, hσ, one_mul, abs_of_pos hh]
        exact safe n hn' hd
      rw [Nat.cast_succ, add_mul, one_mul, mul_add, add_comm]
      exact (F.shift (σ * h) _ hd).mp (F.short hs)
  let n := ⌊t / h⌋₊
  have hn : n ≤ ⌊T / h⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right htT hh.le)
  have hl : (n : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
  have hr : t < ((n : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hs : |σ * (t - n * h)| < r (φ (σ * (n * h)) x) := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact lt_trans (by linarith only [hr]) (safe n hn (survive n hn))
  have he := (F.shift (σ * (t - n * h)) _ (survive n hn)).mp (F.short hs)
  rw [mul_sub, sub_add_cancel] at he
  exact hbad he

/-- The finite-horizon loss has outer measure at most C(T+h)h. -/
theorem measure_lost_le (hσ : |σ| = 1) (hT : 0 ≤ T) (hC : 0 ≤ C) (hh : 0 < h)
    (htube : μ {x | r x ≤ h} ≤ ENNReal.ofReal (C * h ^ 2)) :
    μ (F.lost σ T) ≤ ENNReal.ofReal (C * (T + h) * h) := by
  let I := Finset.range (⌊T / h⌋₊ + 1)
  let A := {x | r x ≤ h}
  have hA : MeasurableSet A := measurableSet_le F.radius measurable_const
  calc
    _ ≤ μ (F.mesh σ h T) := measure_mono (F.lost_subset_mesh hσ hh)
    _ ≤ ∑ n ∈ I, μ (F.dom (σ * (n * h)) ∩ φ (σ * (n * h)) ⁻¹' A) :=
      measure_biUnion_finset_le I (fun n => F.dom (σ * (n * h)) ∩ φ (σ * (n * h)) ⁻¹' A)
    _ ≤ I.card • ENNReal.ofReal (C * h ^ 2) :=
      Finset.sum_le_card_nsmul _ _ _ (fun _ _ => (F.control _ A hA).trans htube)
    _ = ENNReal.ofReal (((⌊T / h⌋₊ + 1 : ℕ) : ℝ) * (C * h ^ 2)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]
      simp only [I, Finset.card_range]
    _ ≤ _ := by
      have hn := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hT hh.le))
      apply ENNReal.ofReal_le_ofReal
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hC hh.le)]

theorem measure_lost_zero (hc : QuadraticTubes μ r C) (hσ : |σ| = 1) (hT : 0 ≤ T) :
    μ (F.lost σ T) = 0 := by
  have hf : Continuous (fun h : ℝ => C * (T + h) * h) := by fun_prop
  have ht : Tendsto (fun h : ℝ => ENNReal.ofReal (C * (T + h) * h)) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hf.tendsto 0)
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds
    (s := Ioi (0 : ℝ)))) ?_)
  filter_upwards [self_mem_nhdsWithin, hc.2] with h hh htube
  exact F.measure_lost_le hσ hT hc.1 hh htube

/-- Survival at all real times on one common set of initial points. -/
def complete : Set X := {x | ∀ t, x ∈ F.dom t}

theorem complete_eq : F.complete = ⋂ n : ℕ, F.dom n ∩ F.dom (-(n : ℝ)) := by
  ext x
  rw [mem_iInter]
  constructor
  · exact fun hx _ => ⟨hx _, hx _⟩
  · intro hx t
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    rcases le_total 0 t with ht | ht
    · exact F.segment (hx n).1 (mem_uIcc.mpr (.inl ⟨ht, (le_abs_self t).trans hn.le⟩))
    · exact F.segment (hx n).2 (mem_uIcc.mpr (.inr ⟨(abs_lt.mp hn).1.le, ht⟩))

theorem measurable_complete : MeasurableSet F.complete := by
  rw [F.complete_eq]
  exact MeasurableSet.iInter fun _ => (F.measurable_dom _).inter (F.measurable_dom _)

theorem complete_ae (hc : QuadraticTubes μ r C) : ∀ᵐ x ∂μ, x ∈ F.complete := by
  have aux (σ : ℝ) (hσ : |σ| = 1) : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∉ F.lost σ n := by
    refine ae_all_iff.mpr fun n => ?_
    rw [ae_iff]
    simpa using F.measure_lost_zero hc hσ (Nat.cast_nonneg n)
  rw [F.complete_eq]
  filter_upwards [aux 1 (by simp), aux (-1) (by simp)] with x hp hm
  refine mem_iInter.mpr fun n => ?_
  have hn : (n : ℝ) ∈ Icc 0 (n : ℝ) := ⟨Nat.cast_nonneg n, le_rfl⟩
  constructor
  · by_contra h
    exact hp n ⟨n, hn, by simpa using h⟩
  · by_contra h
    exact hm n ⟨n, hn, by simpa using h⟩

theorem complete_shift {x : X} (hx : x ∈ F.complete) (t : ℝ) : φ t x ∈ F.complete :=
  fun s => (F.shift s t (hx t)).mpr (hx _)

include F in
/-- With conull survival, applying the one-sided mass estimate also at −t
yields exact preservation for the measurable extension of every time map. -/
theorem preserve (hc : QuadraticTubes μ r C) (t : ℝ) : MeasurePreserving (φ t) μ μ := by
  have hle (u : ℝ) (A : Set X) (hA : MeasurableSet A) : μ (φ u ⁻¹' A) ≤ μ A := by
    refine le_trans (measure_mono_ae ?_) (F.control u A hA)
    filter_upwards [F.complete_ae hc] with x hx h
    exact ⟨hx u, h⟩
  refine ⟨F.measurable t, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (F.measurable t) hA]
  refine le_antisymm (hle t A hA) (le_trans (measure_mono_ae ?_) (hle (-t) _ (F.measurable t hA)))
  filter_upwards [F.complete_ae hc] with x hx h
  have hi := F.add t (-t) (hx _) (hx _)
  rw [add_neg_cancel, F.zero] at hi
  change φ t (φ (-t) x) ∈ A
  rwa [← hi]

/-- The Koopman hypotheses now follow from continuity along each local orbit. -/
theorem dynamics [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasure μ] [NormalSpace X]
    [μ.WeaklyRegular] (hc : QuadraticTubes μ r C)
    (ho : ∀ x, ContinuousOn (fun t => φ t x) {t | x ∈ F.dom t}) :
    Koopman.Dynamics μ φ := by
  refine ⟨F.preserve hc, Eventually.of_forall F.zero, ?_, Koopman.strong_of_orbits _ ?_⟩
  · intro s t
    filter_upwards [F.complete_ae hc] with x hx
    exact F.add s t (hx _) (hx _)
  · filter_upwards [F.complete_ae hc] with x hx
    exact continuousOn_univ.mp ((ho x).mono fun t _ => hx t)

/-- Complete trajectories without an interval of motion in the gluing set. -/
def regular (B : Set X) : Set X :=
  {x | x ∈ F.complete ∧ ∀ a b : ℝ, a < b → ¬∀ u ∈ Ioo a b, φ u x ∈ B}

theorem regular_shift {B : Set X} {x : X} (hx : x ∈ F.regular B) (t : ℝ) :
    φ t x ∈ F.regular B := by
  refine ⟨F.complete_shift hx.1 t, ?_⟩
  intro a b hab hseg
  refine hx.2 (a + t) (b + t) (add_lt_add_left hab _) ?_
  rintro u ⟨ha, hb⟩
  have hu := F.add (u - t) t (hx.1 _) (hx.1 _)
  rw [sub_add_cancel] at hu
  rw [hu]
  exact hseg _ ⟨lt_sub_iff_add_lt.mpr ha, sub_lt_iff_lt_add.mpr hb⟩

/-- Avoidance at rational times suffices to exclude whole intervals.
The resulting condition is invariant even under irrational shifts. -/
theorem regular_ae (hc : QuadraticTubes μ r C) {B : Set X} (hB : μ B = 0) :
    ∀ᵐ x ∂μ, x ∈ F.regular B := by
  have hn : ∀ᵐ x ∂μ, x ∉ B := by simpa [ae_iff] using hB
  have hq : ∀ᵐ x ∂μ, ∀ q : ℚ, φ q x ∉ B :=
    ae_all_iff.mpr fun q => (F.preserve hc q).quasiMeasurePreserving.ae hn
  filter_upwards [F.complete_ae hc, hq] with x hx h
  refine ⟨hx, ?_⟩
  intro a b hab hseg
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  exact h q (hseg q ⟨hqa, hqb⟩)

/-- In a flat chart the signed normal coordinate along the orbit is affine.
A hit in such a chart on a regular trajectory has nonzero normal velocity. -/
theorem transverse {B : Set X} {x : X} (hx : x ∈ F.regular B)
    {U : Set ℝ} (ho : IsOpen U) {v c : ℝ}
    (hchart : ∀ u ∈ U, φ u x ∈ B ↔ v * u + c = 0)
    {t : ℝ} (ht : t ∈ U) (hhit : φ t x ∈ B) : v ≠ 0 := by
  intro hv
  obtain ⟨a, b, ⟨ha, hb⟩, hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  apply hx.2 a b (lt_trans ha hb)
  intro u hu
  apply (hchart _ (hU hu)).mpr
  simpa only [hv, zero_mul] using (hchart t ht).mp hhit

/-- Every compact time set has only finitely many hits when the gluing
set is locally given by a single affine equation in time. A chart missing
the gluing set is represented by the constant equation 1 = 0. -/
theorem finite_crossings {B : Set X} {x : X} (hx : x ∈ F.regular B)
    (hchart : ∀ t : ℝ, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∃ v c : ℝ, ∀ u ∈ U, φ u x ∈ B ↔ v * u + c = 0)
    {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ {t | φ t x ∈ B}).Finite := by
  choose U ho hu hlocal using hchart
  have hsingle (t : ℝ) : (U t ∩ {s | φ s x ∈ B}).Subsingleton := by
    obtain ⟨v, c, he⟩ := hlocal t
    rintro a ⟨ha, hai⟩ b ⟨hb, hbi⟩
    apply mul_left_cancel₀ (F.transverse hx (ho t) he ha hai)
    exact add_right_cancel (((he a ha).mp hai).trans ((he b hb).mp hbi).symm)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho (fun t _ => mem_iUnion.mpr ⟨t, hu t⟩)
  refine (s.finite_toSet.biUnion (fun t _ => (hsingle t).finite)).subset ?_
  rintro a ⟨ha, hai⟩
  obtain ⟨t, ht, hat⟩ := mem_iUnion₂.mp (hs ha)
  exact mem_iUnion₂.mpr ⟨t, ht, hat, hai⟩

end LocalFlow
end Billiards.Regular
