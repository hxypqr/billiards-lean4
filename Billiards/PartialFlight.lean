import Billiards.LocalAnalysis
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extending the one-chart flight estimates

A positive fraction of the singular radius is a uniform lower bound on
local flight time. Neither a global bound for radius variation nor an
assumption about approach to singularities at a finite exit is needed.
-/

open MeasureTheory Filter Topology Set
namespace Billiards.Regular

/-- Continuous induction propagates the unit speed bound to arbitrarily
long intervals on which all the local estimates are valid. -/
theorem unit_speed {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ u in 𝓝 t, |f u - f t| ≤ |u - t|) :
    |f b - f a| ≤ b - a := by
  have hc : ContinuousOn f (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp (h t ht)
    refine Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨min δ ε, lt_min hδ hε, fun x hx => ?_⟩
    rw [Real.dist_eq]
    exact (hh (lt_min_iff.mp hx).1).trans_lt (by
      rw [← Real.dist_eq]
      exact (lt_min_iff.mp hx).2)
  let s := {t : ℝ | |f t - f a| ≤ t - a}
  have hs : IsClosed (s ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (hc.sub continuousOn_const).abs
      (continuousOn_id.sub continuousOn_const)
  have ha : a ∈ s := by simp [s]
  apply hs.Icc_subset_of_forall_mem_nhdsWithin ha _ (right_mem_Icc.mpr hab)
  intro t ht
  have hh := (h t ⟨ht.2.1, ht.2.2.le⟩).filter_mono
    (nhdsWithin_le_nhds (s := Ioi t))
  filter_upwards [hh, self_mem_nhdsWithin] with u hu htu
  rw [abs_of_pos (sub_pos.mpr (show t < u from htu))] at hu
  change |f u - f a| ≤ u - a
  exact (abs_sub_le _ (f t) _).trans ((add_le_add hu ht.1).trans_eq (by ring))

variable {X : Type*} {φ : ℝ → X → X} {r : X → ℝ}

structure PartialFlight (φ : ℝ → X → X) (r : X → ℝ) where
  dom : ℝ → Set X
  zero : ∀ x, φ 0 x = x
  segment : ∀ {x t u}, x ∈ dom t → u ∈ uIcc (0 : ℝ) t → x ∈ dom u
  shift : ∀ {x} s t, x ∈ dom t → (φ t x ∈ dom s ↔ x ∈ dom (s + t))
  add : ∀ {x} s t, x ∈ dom t → x ∈ dom (s + t) → φ (s + t) x = φ s (φ t x)
  scale : ℝ
  positive : 0 < scale
  radius_pos : ∀ x, 0 < r x
  local_step : ∀ x t, |t| < scale * r x → x ∈ dom t ∧ |r (φ t x) - r x| ≤ |t|

namespace PartialFlight

variable (F : PartialFlight φ r)

theorem initial (x : X) : x ∈ F.dom 0 :=
  (F.local_step x 0 (by rw [abs_zero]; exact mul_pos F.positive (F.radius_pos x))).1

theorem step {x : X} {t : ℝ} (ht : x ∈ F.dom t) (u : ℝ)
    (hu : |u - t| < F.scale * r (φ t x)) :
    x ∈ F.dom u ∧ |r (φ u x) - r (φ t x)| ≤ |u - t| := by
  obtain ⟨hd, hv⟩ := F.local_step _ _ hu
  have hd' := (F.shift (u - t) t ht).mp hd
  have he := F.add (u - t) t ht hd'
  rw [sub_add_cancel] at hd' he
  exact ⟨hd', he.symm ▸ hv⟩

theorem interval {x : X} {a b : ℝ} (ha : x ∈ F.dom a) (hb : x ∈ F.dom b)
    {t : ℝ} (ht : t ∈ Icc a b) : x ∈ F.dom t := by
  rcases le_total 0 t with h|h
  · exact F.segment hb (Icc_subset_uIcc ⟨h, ht.2⟩)
  · exact F.segment ha (by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨ht.1,h⟩)

theorem variation {x : X} {a b : ℝ} (ha : x ∈ F.dom a) (hb : x ∈ F.dom b) :
    |r (φ b x) - r (φ a x)| ≤ |b - a| := by
  have h {y z : ℝ} (hy : x ∈ F.dom y) (hz : x ∈ F.dom z) (hle : y ≤ z) :
      |r (φ z x) - r (φ y x)| ≤ z - y := by
    apply unit_speed (f := fun t => r (φ t x)) hle
    intro t ht
    refine Metric.eventually_nhds_iff.mpr
      ⟨F.scale * r (φ t x), mul_pos F.positive (F.radius_pos _), fun u hu => ?_⟩
    rw [Real.dist_eq] at hu
    exact (F.step (F.interval hy hz ht) u hu).2
  rcases le_total a b with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h ha hb hab
  · rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h hb ha hab

/-- Otherwise a uniform mesh of legal steps reaches the alleged exit. -/
theorem approaches {x : X} {t : ℝ} (ht : x ∉ F.dom t) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u, x ∈ F.dom u ∧ |u| ≤ |t| ∧ r (φ u x) < δ := by
  by_contra! h
  have hp := mul_pos F.positive hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (F.scale * δ))
  have hn₀ : 0 < (n : ℝ) := (div_nonneg (abs_nonneg t) hp.le).trans_lt hn
  let u := t / n
  have hu : |u| < F.scale * δ := by
    unfold u
    rw [abs_div, abs_of_pos hn₀, div_lt_iff₀ hn₀, mul_comm]
    exact (div_lt_iff₀ hp).mp hn
  have he : (n : ℝ) * u = t := by unfold u; field_simp
  have hs (i : ℕ) (hi : i ≤ n) : x ∈ F.dom (i * u) := by
    induction i with
    | zero => simpa using F.initial x
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hd := ih hi'
      have hb : |(i : ℝ) * u| ≤ |t| := by
        conv_rhs => rw [← he]
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (abs_nonneg u)
      have hl := h _ hd hb
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (F.shift u _ hd).mp (F.local_step _ u
        (hu.trans_le (mul_le_mul_of_nonneg_left hl F.positive.le))).1
  exact ht (he ▸ hs n le_rfl)

variable [MeasurableSpace X] {μ : Measure X}

/-- Pass the survival and measure estimates to the completeness argument. -/
def localFlow (hm : ∀ t, Measurable (φ t)) (hd : ∀ t, MeasurableSet (F.dom t))
    (hr : Measurable r) (hc : ∀ t (A : Set X), MeasurableSet A →
      μ (F.dom t ∩ φ t ⁻¹' A) ≤ μ A) : LocalFlow μ φ r where
  dom := F.dom
  domain_zero := F.initial
  zero := F.zero
  segment := F.segment
  shift := F.shift
  add := F.add
  measurable := hm
  measurable_dom := hd
  radius := hr
  control := hc
  lip _ _ h₁ h₂ := F.variation h₂ h₁
  approaches := F.approaches

end PartialFlight
end Billiards.Regular
