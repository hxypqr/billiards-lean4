import Billiards.Continuation

/-!
# Equal time steps along a surviving trajectory

The singular radius has a positive minimum on every compact surviving
segment. Thus every sufficiently fine uniform mesh uses only legal local
steps. Conversely any legal mesh gives a genuine continuation.
-/

noncomputable section
open Set Filter Topology

namespace Billiards.Regular.Launch

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} (L : Launch X r)

/-- Every step starts within its permitted time scale. -/
def Good (s : ℝ) (n : ℕ) : Set X :=
  {x | ∀ k : ℕ, k < n → |s| < L.scale * r ((L.step s)^[k] x)}

variable [T2Space X]

/-- A legal sequence of local flights is an arc of the continued flow. -/
theorem good_reaches (s : ℝ) (n : ℕ) {x : X} (hx : x ∈ L.Good s n) :
    Reaches L.step x (n * s) ((L.step s)^[n] x) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Function.iterate_zero_apply]
    have h := L.short (x := x) (t := 0) (by
      rw [abs_zero]
      exact mul_pos L.pos (L.radius x))
    rwa [L.start] at h
  | succ n ih =>
    have h := ih fun k hk => hx k (Nat.lt_succ_of_lt hk)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, Function.iterate_succ_apply']
    exact h.trans (L.short (hx n (Nat.lt_succ_self n)))

/-- A surviving compact segment stays uniformly away from the singular set.
Continuity of the radius along that segment follows from the speed bound. -/
theorem uniform_radius (t : ℝ) {x : X} (hx : x ∈ L.dom t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ uIcc 0 t, δ ≤ r (L.flow u x) := by
  have hs {u : ℝ} (hu : u ∈ uIcc 0 t) : x ∈ L.flight.dom u :=
    L.flight.segment hx hu
  have hl : LipschitzOnWith 1 (fun u => r (L.flow u x)) (uIcc 0 t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      L.flight.variation (hs hv) (hs hu)
  obtain ⟨a, _, ha⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hl.continuousOn
  exact ⟨r (L.flow a x), L.radius _, fun _ hu => ha hu⟩

/-- The ordered segment works for both signs of the prescribed time. -/
private theorem mesh_mem {k n : ℕ} (hk : k ≤ n) (s : ℝ) :
    k * s ∈ uIcc 0 (n * s) := by
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  rcases le_total 0 s with hs | hs
  · exact mem_uIcc.mpr (.inl ⟨mul_nonneg (Nat.cast_nonneg k) hs,
      mul_le_mul_of_nonneg_right hkn hs⟩)
  · exact mem_uIcc.mpr (.inr ⟨mul_le_mul_of_nonpos_right hkn hs,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hs⟩)

/-- If the time increment is below the local scale along the segment, the
discrete trajectory is legal at every intermediate mesh point. -/
theorem good_of_uniform (s : ℝ) (n : ℕ) {x : X}
    (h : ∀ u ∈ uIcc 0 (n * s), |s| < L.scale * r (L.flow u x)) :
    x ∈ L.Good s n := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hprev : x ∈ L.Good s k := fun j hj => ih j hj (hj.trans hk)
    rw [← L.value (L.good_reaches s k hprev)]
    exact h _ (mesh_mem hk.le s)

/-- Every sufficiently fine subdivision of a surviving time is legal. -/
theorem eventually_good (t : ℝ) {x : X} (hx : x ∈ L.dom t) :
    ∀ᶠ n : ℕ in atTop, x ∈ L.Good (t / n) n := by
  obtain ⟨δ, hδ, hmin⟩ := L.uniform_radius t hx
  have hsmall : ∀ᶠ n : ℕ in atTop, |t / n| < L.scale * δ :=
    (tendsto_const_div_atTop_nhds_zero_nat t).abs.eventually
      (gt_mem_nhds (by rw [abs_zero]; exact mul_pos L.pos hδ))
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hs hn
  apply L.good_of_uniform
  rw [mul_div_cancel₀ t (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  exact fun u hu => hs.trans_le (mul_le_mul_of_nonneg_left (hmin u hu) L.pos.le)

end Billiards.Regular.Launch
