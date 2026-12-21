import Billiards.FlatLaunch
import Billiards.Frame
import Billiards.Lift

/-!
# Forgetting the transverse column in a flat launch

Rigid changes of coordinates transport the relation of equal position and
equal first column across overlaps. Saturation of the admissible patches
then puts two related points in a common short-flight chart. The relation
can also identify the two sheets of an involutive cover.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function

namespace Billiards.Development.FlatAtlas

open Billiards.Regular

variable {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} {ρ : Measure (E × Frame E)} {r : X → ℝ}
    (A : FlatAtlas ι μ ρ Frame.v r)

/-- Two points in a specified chart represent the same position and velocity. -/
def sameIn (i : ι) (x y : X) : Prop :=
  x ∈ (A.chart i).e.source ∧ y ∈ (A.chart i).e.source ∧
  ((A.chart i).e x).1 = ((A.chart i).e y).1 ∧
  Frame.v ((A.chart i).e x).2 = Frame.v ((A.chart i).e y).2

/-- Equality after forgetting the transverse frame vector in a common chart. -/
def sameFrame (x y : X) : Prop := ∃ i, A.sameIn i x y

/-- The transition formula holds over the whole common position fiber.
Patch membership and radius are independent of the frame at fixed position. -/
structure FrameFibers : Prop where
  change : ∀ i j x, x ∈ (A.chart i).e.source → x ∈ (A.chart j).e.source →
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (b : E), ∀ y ∈ (A.chart i).e.source,
      ((A.chart i).e x).1 = ((A.chart i).e y).1 →
      y ∈ (A.chart j).e.source ∧ (A.chart j).e y =
        (Q ((A.chart i).e y).1 + b, Frame.map Q.toLinearIsometry ((A.chart i).e y).2)
  saturated : ∀ i x y, x ∈ A.patch i → y ∈ (A.chart i).e.source →
    ((A.chart i).e x).1 = ((A.chart i).e y).1 → y ∈ A.patch i
  radius : ∀ i x y, x ∈ (A.chart i).e.source → y ∈ (A.chart i).e.source →
    ((A.chart i).e x).1 = ((A.chart i).e y).1 → r x = r y

theorem sameFrame_refl (x : X) : A.sameFrame x x := by
  obtain ⟨i, hx⟩ := A.cover x
  exact ⟨i, A.source i hx, A.source i hx, rfl, rfl⟩

theorem sameFrame_symm {x y : X} (h : A.sameFrame x y) : A.sameFrame y x := by
  obtain ⟨i, hx, hy, hp, hv⟩ := h
  exact ⟨i, hy, hx, hp.symm, hv.symm⟩

/-- In full frame charts it suffices to specify the transition between
inverse charts on each position fiber, as in the atlas rotation construction. -/
theorem FrameFibers.ofTransition
    (full : ∀ i z, z ∈ (A.chart i).e.target → ∀ k : Frame E, (z.1, k) ∈ (A.chart i).e.target)
    (change : ∀ i j x, x ∈ (A.chart i).e.source → x ∈ (A.chart j).e.source →
      ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ k : Frame E, (A.chart i).e.symm (((A.chart i).e x).1, k) =
        (A.chart j).e.symm (((A.chart j).e x).1, Frame.map Q.toLinearIsometry k))
    (saturated : ∀ i x y, x ∈ A.patch i → y ∈ (A.chart i).e.source →
      ((A.chart i).e x).1 = ((A.chart i).e y).1 → y ∈ A.patch i)
    (radius : ∀ i x y, x ∈ (A.chart i).e.source → y ∈ (A.chart i).e.source →
      ((A.chart i).e x).1 = ((A.chart i).e y).1 → r x = r y) :
    A.FrameFibers where
  saturated := saturated
  radius := radius
  change i j x hi hj := by
    obtain ⟨Q, hQ⟩ := change i j x hi hj
    refine ⟨Q, ((A.chart j).e x).1 - Q ((A.chart i).e x).1, ?_⟩
    intro y hy he
    have h := hQ ((A.chart i).e y).2
    rw [he, Prod.mk.eta, (A.chart i).e.left_inv hy] at h
    have ht := full j _ ((A.chart j).e.map_source hj)
      (Frame.map Q.toLinearIsometry ((A.chart i).e y).2)
    refine ⟨h.symm ▸ (A.chart j).e.map_target ht, ?_⟩
    rw [he, add_sub_cancel, ← (A.chart j).e.right_inv ht]
    exact congrArg (A.chart j).e h

/-- A deck transformation with a common position map and orthogonal frame
map over each source fiber respects the forgotten-column relation. -/
theorem sameFrame_map (d : X → X)
    (hd : ∀ i x, x ∈ (A.chart i).e.source → ∃ (j : ι) (p : E) (Q : E ≃ₗᵢ[ℝ] E),
      ∀ y ∈ (A.chart i).e.source, ((A.chart i).e x).1 = ((A.chart i).e y).1 →
        d y ∈ (A.chart j).e.source ∧
          (A.chart j).e (d y) = (p, Frame.map Q.toLinearIsometry ((A.chart i).e y).2))
    {x y : X} (h : A.sameFrame x y) : A.sameFrame (d x) (d y) := by
  obtain ⟨i, hx, hy, hp, hv⟩ := h
  obtain ⟨j, p, Q, hQ⟩ := hd i x hx
  obtain ⟨hx', ex⟩ := hQ x hx rfl
  obtain ⟨hy', ey⟩ := hQ y hy hp
  refine ⟨j, hx', hy', ?_, ?_⟩
  · rw [ex, ey]
  · rw [ex, ey]
    exact congrArg Q hv

namespace FrameFibers

variable {A} (H : A.FrameFibers) {x y z : X}
include H

/-- A shared velocity in one chart gives the same equality in every chart
containing the first point, including membership of the second point. -/
theorem in_chart (h : A.sameFrame x y) (j : ι) (hx : x ∈ (A.chart j).e.source) :
    A.sameIn j x y := by
  obtain ⟨i, hi, hy, hp, hv⟩ := h
  obtain ⟨Q, b, he⟩ := H.change i j x hi hx
  obtain ⟨hy', hey⟩ := he y hy hp
  have hex := (he x hi rfl).2
  refine ⟨hx, hy', ?_, ?_⟩
  · rw [hex, hey, hp]
  · rw [hex, hey]
    exact congrArg Q hv

theorem trans (h : A.sameFrame x y) (k : A.sameFrame y z) : A.sameFrame x z := by
  obtain ⟨i, hx, hy, hp, hv⟩ := h
  obtain ⟨_, hz, hq, hw⟩ := H.in_chart k i hy
  exact ⟨i, hx, hz, hp.trans hq, hv.trans hw⟩

theorem equivalence : Equivalence A.sameFrame :=
  ⟨A.sameFrame_refl, A.sameFrame_symm, H.trans⟩

theorem same_radius (h : A.sameFrame x y) : r x = r y := by
  obtain ⟨i, hx, hy, hp, _⟩ := h
  exact H.radius i x y hx hy hp

/-- The patch chosen for the first point also admits the second lift. -/
theorem common_patch (h : A.sameFrame x y) :
    ∃ i, x ∈ A.patch i ∧ y ∈ A.patch i ∧ A.sameIn i x y := by
  obtain ⟨i, hx⟩ := A.cover x
  have hi := H.in_chart h i (A.source i hx)
  exact ⟨i, hx, H.saturated i x y hx hi.2.1 hi.2.2.1, hi⟩

variable [T2Space X]

/-- The local formula for flight depends only on the first column. -/
theorem step (h : A.sameFrame x y) (t : ℝ) (ht : |t| < A.launch.scale * r x) :
    A.sameFrame (A.launch.step t x) (A.launch.step t y) := by
  obtain ⟨i, hx, hy, _, _, hp, hv⟩ := H.common_patch h
  have hu : |t| < A.scale * r y := by rw [← H.same_radius h]; exact ht
  refine ⟨i, A.step_mem i x hx t ht, A.step_mem i y hy t hu, ?_, ?_⟩
  · rw [A.step_chart i x hx t ht, A.step_chart i y hy t hu]
    exact congrArg₂ (fun (p u : E) => p + t • u) hp hv
  · rw [A.step_chart i x hx t ht, A.step_chart i y hy t hu]
    exact hv

theorem compatible : Launch.Compatible A.launch A.sameFrame :=
  ⟨A.sameFrame_symm, H.same_radius, H.step⟩

theorem continued (h : A.sameFrame x y) (t : ℝ) :
    A.sameFrame (A.launch.flow t x) (A.launch.flow t y) :=
  H.compatible.continued h t

end FrameFibers

end Billiards.Development.FlatAtlas

namespace Billiards.Regular.Launch

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} {L : Launch X r}
    {R : X → X → Prop} {d : X → X}

/-- Forget the sheet as well as the information already identified by R. -/
def withDeck (R : X → X → Prop) (d : X → X) (x y : X) : Prop :=
  R x y ∨ R (d x) y

/-- A sheet involution respects the fibers, radius and short flight. -/
structure Deck (L : Launch X r) (R : X → X → Prop) (d : X → X) : Prop where
  involutive : Involutive d
  preserve : ∀ {x y}, R x y → R (d x) (d y)
  radius : ∀ x, r (d x) = r x
  commute : ∀ x t, |t| < L.scale * r x → d (L.step t x) = L.step t (d x)

namespace Deck

variable (D : Deck L R d) {x y z : X}

include D in
theorem symm (hs : ∀ {x y}, R x y → R y x) (h : withDeck R d x y) :
    withDeck R d y x := by
  rcases h with h | h
  · exact .inl (hs h)
  · exact .inr (by simpa only [D.involutive x] using D.preserve (hs h))

include D in
theorem equivalence (he : Equivalence R) : Equivalence (withDeck R d) := by
  refine ⟨fun x => .inl (he.refl x), D.symm he.symm, ?_⟩
  intro x y z h k
  rcases h with h | h <;> rcases k with k | k
  · exact .inl (he.trans h k)
  · exact .inr (he.trans (D.preserve h) k)
  · exact .inr (he.trans h k)
  · have hx := D.preserve h
    rw [D.involutive] at hx
    exact .inl (he.trans hx k)

include D in
/-- Either representative of a physical state gives compatible launches. -/
theorem compatible (H : Compatible L R) : Compatible L (withDeck R d) where
  symm := D.symm H.symm
  radius := by
    rintro x y (h | h)
    · exact H.radius h
    · exact (D.radius x).symm.trans (H.radius h)
  step := by
    rintro x y (h | h) t ht
    · exact .inl (H.step h t ht)
    · right
      rw [D.commute x t ht]
      exact H.step h t (by rw [D.radius]; exact ht)

/-- Local commutation in a neighborhood of zero already implies commutation
on the whole short flight. The same local identity makes the transformed
path continuous, so no global continuity assumption on the deck map is needed. -/
theorem commute_of_germ [T2Space X] (hr : ∀ x, r (d x) = r x)
    (hg : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), d (L.step t x) = L.step t (d x))
    (x : X) (t : ℝ) (ht : |t| < L.scale * r x) :
    d (L.step t x) = L.step t (d x) := by
  let I := {s : ℝ | |s| < L.scale * r x}
  let p (s : ℝ) := d (L.step s x)
  have hlocal (s : ℝ) (hs : s ∈ I) :
      ∀ᶠ u in 𝓝 s, p u = L.step (u - s) (p s) := by
    have hsub : Tendsto (fun u => u - s) (𝓝 s) (𝓝 0) := by
      simpa only [sub_self] using (show Continuous (fun u : ℝ => u - s) by fun_prop).tendsto s
    filter_upwards [(L.arc x).local_eq s hs, hsub.eventually (hg (L.step s x))]
      with u hu hd
    exact (congrArg d hu).trans hd
  have hp : Arc L.step I p := by
    refine ⟨(L.arc x).opened, (L.arc x).connected, ?_, hlocal⟩
    intro s hs
    have hzero : |(0 : ℝ)| < L.scale * r (p s) := by
      rw [abs_zero]
      exact mul_pos L.pos (L.radius _)
    have hc : ContinuousAt (fun u => L.step (u - s) (p s)) s :=
      ((L.arc (p s)).cont (s - s) (by simpa only [Set.mem_setOf_eq, sub_self] using hzero)).comp
        (f := fun u => u - s) (by fun_prop)
    exact hc.congr ((hlocal s hs).mono fun _ he => he.symm)
  have hq : Arc L.step I (fun u => L.step u (d x)) := by
    simpa only [I, hr] using L.arc (d x)
  have hz : (0 : ℝ) ∈ I := by
    change |(0 : ℝ)| < L.scale * r x
    rw [abs_zero]
    exact mul_pos L.pos (L.radius _)
  exact hp.unique hq (a := 0) ⟨hz, hz⟩ (by simp only [p, L.start]) ⟨ht, ht⟩

theorem ofGerm [T2Space X] (hi : Involutive d)
    (hp : ∀ {x y}, R x y → R (d x) (d y)) (hr : ∀ x, r (d x) = r x)
    (hg : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), d (L.step t x) = L.step t (d x)) :
    Deck L R d := ⟨hi, hp, hr, commute_of_germ hr hg⟩

end Deck

end Billiards.Regular.Launch
