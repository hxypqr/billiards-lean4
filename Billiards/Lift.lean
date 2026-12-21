import Billiards.LocalFlight
import Billiards.PolytopeCore
import Billiards.Twist

/-!
# Constructing a physical factor from the local flight rule

A physical lift, for instance an extra orthogonal vector or a choice of
sheet, need not be unique. A relation on lifted states records compatible
choices, including at seam points. Agreement of the elementary local steps
suffices for agreement of the time maps, by using the same fine mesh.
-/

noncomputable section
open MeasureTheory Filter Set Topology

namespace Billiards.Regular.Launch

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} {L : Launch X r}

structure Compatible (L : Launch X r) (R : X → X → Prop) : Prop where
  symm : ∀ {x y}, R x y → R y x
  radius : ∀ {x y}, R x y → r x = r y
  step : ∀ {x y}, R x y → ∀ s, |s| < L.scale * r x → R (L.step s x) (L.step s y)

namespace Compatible

variable {R : X → X → Prop} (H : Compatible L R) {x y : X}

include H in
theorem transfer (he : R x y) (s : ℝ) (n : ℕ) (hx : x ∈ L.Good s n) :
    y ∈ L.Good s n ∧ R ((L.step s)^[n] x) ((L.step s)^[n] y) := by
  have hi (k : ℕ) (hk : k ≤ n) : R ((L.step s)^[k] x) ((L.step s)^[k] y) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact H.step (ih (Nat.le_of_succ_le hk)) s (hx k hk)
  exact ⟨fun k hk => by rw [← H.radius (hi k hk.le)]; exact hx k hk, hi n le_rfl⟩

variable [T2Space X]

include H in
theorem on_domain (he : R x y) (t : ℝ) (hx : x ∈ L.dom t) :
    y ∈ L.dom t ∧ R (L.flow t x) (L.flow t y) := by
  obtain ⟨n, hn, hx'⟩ := ((eventually_gt_atTop 0).and (L.eventually_good t hx)).exists
  obtain ⟨hy, hxy⟩ := H.transfer he _ n hx'
  have hr (z : X) (h : z ∈ L.Good (t / n) n) :
      Reaches L.step z t ((L.step (t / n))^[n] z) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' := L.good_reaches (t/n) n h
    rwa [show (n : ℝ) * (t / n) = t by field_simp] at h'
  exact ⟨⟨_, hr y hy⟩, by rw [L.value (hr x hx'), L.value (hr y hy)]; exact hxy⟩

include H in
theorem continued (he : R x y) (t : ℝ) : R (L.flow t x) (L.flow t y) := by
  by_cases hx : x ∈ L.dom t
  · exact (H.on_domain he t hx).2
  have hy : y ∉ L.dom t := fun h => hx (H.on_domain (H.symm he) t h).1
  rw [flow, dif_neg hx, flow, dif_neg hy]
  exact he

end Compatible

variable {S : Type*} [MeasurableSpace S] [MeasurableSpace X] {ν : Measure X} {μ : Measure S}

/-- No global trajectory or factorization law is required of the lift.
The section may be chosen independently of the measure on each fiber. -/
structure Lift (L : Launch X r) (ν : Measure X) (μ : Measure S) where
  project : X → S
  preserve : MeasurePreserving project ν μ
  choose : S → X
  measurable : Measurable choose
  same : X → X → Prop
  compatible : Compatible L same
  agree : ∀ {x y}, same x y → project x = project y
  section_ae : ∀ᵐ x ∂ν, same x (choose (project x))

namespace Lift

variable (P : Lift L ν μ)

def physical (t : ℝ) (s : S) : S := P.project (L.flow t (P.choose s))

variable [T2Space X]

def folding : Polygon.Folding ν μ L.flow P.physical where
  fold := P.project
  preserve := P.preserve
  intertwine t := P.section_ae.mono fun _ h => P.agree (P.compatible.continued h t)

theorem measurable_physical (h : L.Control ν) (t : ℝ) : Measurable (P.physical t) :=
  P.preserve.measurable.comp ((h.measurable t).comp P.measurable)

end Lift
end Billiards.Regular.Launch
