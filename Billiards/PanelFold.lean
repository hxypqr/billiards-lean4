import Billiards.Panel
import Billiards.WallFlow

/-!
# Physical coordinates on a panel atlas

On the two open sheets the first frame column reads the physical velocity.
At a seam the atlas cover supplies a disk, whose entire source has the same
folding formula, including its two open halves.
-/

noncomputable section
open Set Filter Topology Metric
namespace Billiards.Polytope.Wall.Panel

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    {W : Wall Ω n} {f : Frame E}

/-- A flat atlas made from the physical panels has the two local laws
needed to read its straight flights as billiard trajectories. -/
theorem frameFold (h : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (hw : W.region ⊆ Ω) (P : κ → Panel W)
    (front : ∃ i, P i = .front) (back : ∃ i, P i = .back)
    (A : Wall.System κ W c f (Wall.density Ω))
    (hc : ∀ i, A.chart i = (Panel.win f h hb hw (P i)).chart) :
    Facet.FrameFold A Ω n W.position (fun x => (W.read h f x).2.val) where
  regular := by
    intro x hx
    suffices ∃ (i : κ) (C : Window W f), A.chart i = C.chart ∧
        x ∈ range C.place ∧ (∀ q, W.position (C.place q) = q.1.val) ∧
        ∀ q, (W.read h f (C.place q)).2.val = Frame.v q.2 by
      obtain ⟨i, C, he, hxC, hp, hv⟩ := this
      have hs : x ∈ (A.chart i).e.source := by rw [he]; exact hxC
      refine ⟨i, LinearIsometryEquiv.refl ℝ E, 0, hs, ?_, ?_⟩
      · obtain ⟨q, rfl⟩ := hxC
        rw [he]
        change (W.read h f (C.place q)).2.val = Frame.v (C.coord (C.place q)).2
        rw [C.coord_place]
        exact hv q
      · filter_upwards [(A.openSource i).eventually_mem hs] with y hy
        rw [he] at hy ⊢
        change y ∈ range C.place at hy
        obtain ⟨q, rfl⟩ := hy
        change W.position (C.place q) = (C.coord (C.place q)).1 + 0
        rw [C.coord_place, add_zero]
        exact hp q
    obtain ⟨q, rfl | rfl⟩ := W.off_cases (x := x) (fun he => he hx)
    · obtain ⟨i, hi⟩ := front
      refine ⟨i, Window.first W f h hb, ?_, ⟨q, rfl⟩, W.position_first, ?_⟩
      · rw [hc i, hi]; rfl
      · intro z
        change (W.read h f (W.first z)).2.val = Frame.v z.2
        rw [W.read_first]; rfl
    · obtain ⟨i, hi⟩ := back
      refine ⟨i, Window.second W f h hb, ?_, ⟨q, rfl⟩, W.position_second, ?_⟩
      · rw [hc i, hi]; rfl
      · intro z
        change (W.read h f (W.second z)).2.val = Frame.v z.2
        rw [W.read_second]; rfl
  contact := by
    intro x hx
    obtain ⟨i, hi⟩ := A.cover x
    have hs := A.source i hi
    have he := hc i
    cases hP : P i with
    | front =>
      rw [he, hP] at hs
      change x ∈ range W.first at hs
      obtain ⟨q, rfl⟩ := hs
      exact (hx q.1.property).elim
    | back =>
      rw [he, hP] at hs
      change x ∈ range W.second at hs
      obtain ⟨q, rfl⟩ := hs
      exact (hx q.1.property).elim
    | face j p s D =>
      rw [hP] at he
      let C := Window.facet D hw hb f
      change A.chart i = C.chart at he
      refine ⟨i, LinearIsometryEquiv.refl ℝ E, 0, j, p, s, hs, D.patch, ?_, ?_⟩
      · rw [add_zero]
        have ht := (A.chart i).e.map_source hs
        rw [he] at ht ⊢
        exact ht.1
      · filter_upwards [(A.openSource i).eventually_mem hs] with y hy
        rw [he] at hy ⊢
        change y ∈ range D.chart at hy
        obtain ⟨q, rfl⟩ := hy
        have hq : C.chart.e (D.chart q) = (q.1.val, q.2) := C.coord_place q
        rw [hq, add_zero]
        exact D.position_chart q

end Billiards.Polytope.Wall.Panel
