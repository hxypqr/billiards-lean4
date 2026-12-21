import Billiards.Mesh

/-!
# Measurability and measure control of the maximal flow

For a fixed time, any sufficiently fine uniform mesh succeeds on each
surviving trajectory. Its successive steps have a measure bound on their
small domains. A countable increasing union of intersections passes this
bound to the full survival domain, with no global itinerary assumption.
-/

noncomputable section
open MeasureTheory Set Filter Topology

namespace Billiards.Regular.Launch

variable {X : Type*} [TopologicalSpace X] [T2Space X] {r : X → ℝ}
    (L : Launch X r)

def walk (s : ℝ) (n : ℕ) (A : Set X) : Set X :=
  L.Good s n ∩ (L.step s)^[n] ⁻¹' A

omit [T2Space X] in
theorem walk_succ (s : ℝ) (n : ℕ) (A : Set X) :
    L.walk s (n+1) A = {x | |s| < L.scale * r x} ∩ L.step s ⁻¹' L.walk s n A := by
  ext x
  constructor
  · rintro ⟨hg, hx⟩
    refine ⟨hg 0 (Nat.zero_lt_succ n), fun k hk => ?_, ?_⟩
    · simpa only [Function.iterate_succ_apply] using hg (k+1) (Nat.succ_lt_succ hk)
    · change (L.step s)^[n+1] x ∈ A at hx
      rwa [Function.iterate_succ_apply] at hx
  · rintro ⟨h, hg, hx⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero => exact h
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact hg k (Nat.lt_of_succ_lt_succ hk)
    · change (L.step s)^[n+1] x ∈ A
      rw [Function.iterate_succ_apply]
      exact hx

omit [T2Space X] in
theorem walk_zero (s : ℝ) (A : Set X) : L.walk s 0 A = A := by
  ext x
  exact ⟨fun h => h.2, fun hx => ⟨fun _ hk => (Nat.not_lt_zero _ hk).elim, hx⟩⟩

def stable (t : ℝ) (A : Set X) (k : ℕ) : Set X :=
  ⋂ n : ℕ, ⋂ (_ : k ≤ n), L.walk (t / n) n A

omit [T2Space X] in
theorem increasing (t : ℝ) (A : Set X) : Monotone (L.stable t A) := by
  intro k m hkm x hx
  exact mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hx n (hkm.trans hn)

theorem survival (t : ℝ) (A : Set X) :
    L.dom t ∩ L.flow t ⁻¹' A = ⋃ k, L.stable t A k := by
  have he (n : ℕ) (hn : 1 ≤ n) (x : X) (hx : x ∈ L.Good (t / n) n) :
      Reaches L.step x t ((L.step (t / n))^[n] x) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have h := L.good_reaches (t/n) n hx
    rwa [show (n : ℝ) * (t / n) = t by field_simp] at h
  ext x
  constructor
  · rintro ⟨hd, ha⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp (L.eventually_good t hd)
    refine mem_iUnion.mpr ⟨max 1 k, mem_iInter₂.mpr fun n hn => ?_⟩
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
    refine ⟨hk n h₂, ?_⟩
    rw [mem_preimage, ← L.value (he n h₁ x (hk n h₂))]
    exact ha
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨hg, ha⟩ := mem_iInter₂.mp hk (k + 1) (Nat.le_succ k)
    have h := he _ (Nat.succ_pos k) x hg
    exact ⟨⟨_, h⟩, by rw [mem_preimage, L.value h]; exact ha⟩

variable [MeasurableSpace X] {μ : Measure X}

/-- The small-domain condition only concerns a single regular chart. -/
def Control (μ : Measure X) : Prop :=
  ∀ s (A : Set X), MeasurableSet A →
    MeasurableSet ({x | |s| < L.scale * r x} ∩ L.step s ⁻¹' A) ∧
    μ ({x | |s| < L.scale * r x} ∩ L.step s ⁻¹' A) ≤ μ A

variable {L}

omit [T2Space X] in
theorem Control.iterated (h : L.Control μ) (s : ℝ) (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (L.walk s n A) ∧ μ (L.walk s n A) ≤ μ A := by
  induction n with
  | zero => rw [walk_zero]; exact ⟨hA, le_rfl⟩
  | succ n ih =>
    rw [walk_succ]
    obtain ⟨hm, hb⟩ := h s _ ih.1
    exact ⟨hm, hb.trans ih.2⟩

theorem Control.survives (h : L.Control μ) (t : ℝ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (L.dom t ∩ L.flow t ⁻¹' A) ∧ μ (L.dom t ∩ L.flow t ⁻¹' A) ≤ μ A := by
  rw [L.survival, (L.increasing t A).measure_iUnion]
  refine ⟨MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (h.iterated _ _ hA).1, iSup_le fun k => ?_⟩
  exact (measure_mono (iInter₂_subset k le_rfl)).trans (h.iterated _ k hA).2

theorem Control.domain (h : L.Control μ) (t : ℝ) : MeasurableSet (L.dom t) := by
  simpa using (h.survives t MeasurableSet.univ).1

theorem Control.measurable (h : L.Control μ) (t : ℝ) : Measurable (L.flow t) := by
  intro A hA
  have he : L.flow t ⁻¹' A = (L.dom t ∩ L.flow t ⁻¹' A) ∪ ((L.dom t)ᶜ ∩ A) := by
    ext x
    by_cases hx : x ∈ L.dom t
    · simp [hx]
    · simp [flow, hx]
  rw [he]
  exact (h.survives t hA).1.union ((h.domain t).compl.inter hA)

def localFlow (h : L.Control μ) (hr : Measurable r) : LocalFlow μ L.flow r :=
  L.flight.localFlow h.measurable h.domain hr fun t _ hA => (h.survives t hA).2

theorem complete_continuous (h : L.Control μ) (hr : Measurable r) {x : X}
    (hx : x ∈ (localFlow h hr).complete) : Continuous fun t => L.flow t x :=
  continuous_iff_continuousAt.mpr fun t => (L.near (hx t)).1

theorem dynamics [BorelSpace X] [NormalSpace X] [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (h : L.Control μ) (hr : Measurable r) {C : ℝ} (ht : QuadraticTubes μ r C) :
    Koopman.Dynamics μ L.flow :=
  (localFlow h hr).dynamics_of_complete ht
    (Eventually.of_forall fun _ hx => complete_continuous h hr hx)

end Billiards.Regular.Launch
