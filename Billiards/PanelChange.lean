import Billiards.Panel

/-!
# Rigid changes between all panels of the frame double

On an overlap of a sheet with an unfolded ball, the first sheet uses the
identity and the second uses reflection in the center wall. The inverse
formulas use the inverse affine isometry. For two balls the disk transition
theorem also handles points on the seam. All changes work on a neighborhood
of the base point simultaneously for every frame.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Billiards.Reflection
open scoped RealInnerProductSpace

namespace Billiards.Polytope.Wall.Panel

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n}

private def Changes {f : Frame E} (P Q : Window W f) (x : W.State) : Prop :=
  ∃ (L : E ≃ₗᵢ[ℝ] E) (b : E), ∀ᶠ z in 𝓝 (P.coord x).1, ∀ k : Frame E,
    z ∈ P.U ∧ L z + b ∈ Q.U ∧ P.put (z, k) = Q.put (L z + b, Frame.map L.toLinearIsometry k)

private theorem identity {f : Frame E} (P : Window W f) {x : W.State}
    (hx : x ∈ range P.place) : Changes P P x := by
  have hu : (P.coord x).1 ∈ P.U := (P.partialMap.map_source hx).1
  refine ⟨LinearIsometryEquiv.refl ℝ E, 0, ?_⟩
  filter_upwards [P.opened.mem_nhds hu] with z hz
  intro k
  rw [add_zero]
  exact ⟨hz, hz, rfl⟩

/-- An overlap formula centered on one side automatically gives the
formula on the other side with the inverse rigid transformation. -/
private theorem reverse {f : Frame E} {P Q : Window W f} {x : W.State}
    (hx : x ∈ range P.place) (h : Changes P Q x) : Changes Q P x := by
  obtain ⟨L, b, hL⟩ := h
  have hcenter : (Q.coord x).1 = L (P.coord x).1 + b := by
    obtain ⟨_, hq, he⟩ := hL.self_of_nhds (P.coord x).2
    have hi : P.put (P.coord x) = x := P.partialMap.left_inv hx
    rw [Prod.mk.eta, hi] at he
    have hcoord := Q.partialMap.right_inv
      (x := (L (P.coord x).1 + b, Frame.map L.toLinearIsometry (P.coord x).2))
      ⟨hq, mem_univ _⟩
    exact congrArg Prod.fst ((congrArg Q.coord he).trans hcoord)
  let c := -L.symm b
  have hc : Tendsto (fun z => L.symm z + c) (𝓝 (Q.coord x).1) (𝓝 (P.coord x).1) := by
    have ha : Continuous (fun z => L.symm z + c) := L.symm.continuous.add continuous_const
    simpa only [hcenter, c, map_add, L.symm_apply_apply, add_neg_cancel_right] using
      ha.tendsto (Q.coord x).1
  refine ⟨L.symm, c, ?_⟩
  filter_upwards [hc.eventually hL] with z hz
  intro k
  have hm : Frame.map L.toLinearIsometry (Frame.map L.symm.toLinearIsometry k) = k :=
    Frame.ext (L.apply_symm_apply _) (L.apply_symm_apply _)
  have hpos : L (L.symm z + c) + b = z := by simp [c]
  have hu := hz (Frame.map L.symm.toLinearIsometry k)
  rw [hpos, hm] at hu
  exact ⟨hu.2.1, hu.1, hu.2.2.symm⟩

variable [Nonempty ι] (f : Frame E) (h : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) (hw : W.region ⊆ Ω)
    {i j : ι} {p q : E} {r s : ℝ}

private theorem front_face (A : W.Disk i p r) {x : W.State}
    (hi : x ∈ range (Window.first W f h hb).place)
    (hj : x ∈ range (Window.facet A hw hb f).place) :
    Changes (Window.first W f h hb) (Window.facet A hw hb f) x := by
  obtain ⟨⟨u, g⟩, rfl⟩ := hi
  have hx : u.val ∈ ball p r := by
    obtain ⟨z, hz⟩ := hj
    exact (show W.position (W.first (u, g)) ∈ ball p r from
      (show A.chart z = W.first (u, g) from hz) ▸ A.chart_mem z)
  have hu : u.val ∈ Facet.left (n i) p r := by
    rw [A.patch.left_interior]
    exact ⟨hx, u.property⟩
  refine ⟨LinearIsometryEquiv.refl ℝ E, 0, ?_⟩
  rw [Window.coord_place]
  filter_upwards [(Facet.left_open _ _ _).mem_nhds hu] with z hz
  intro k
  rw [add_zero]
  have ha := A.left hz.1 hz.2
  refine ⟨ha, hz.1, ?_⟩
  rw [Window.put_eq _ _ ha, Window.put_eq _ _ hz.1]
  exact (A.chart_left (⟨z, hz.1⟩, k) hz.2).symm

private theorem back_face (A : W.Disk i p r) {x : W.State}
    (hi : x ∈ range (Window.second W f h hb).place)
    (hj : x ∈ range (Window.facet A hw hb f).place) :
    Changes (Window.second W f h hb) (Window.facet A hw hb f) x := by
  obtain ⟨⟨u, g⟩, rfl⟩ := hi
  have hx : u.val ∈ ball p r := by
    obtain ⟨z, hz⟩ := hj
    exact (show W.position (W.second (u, g)) ∈ ball p r from
      (show A.chart z = W.second (u, g) from hz) ▸ A.chart_mem z)
  have hu : u.val ∈ Facet.left (n i) p r := by
    rw [A.patch.left_interior]
    exact ⟨hx, u.property⟩
  let b := p - mirror (n i) p
  have he (z : E) : Facet.reflect (n i) p z = mirror (n i) z + b := by
    rw [Facet.reflect_apply, map_sub]
    unfold b
    abel
  refine ⟨mirror (n i), b, ?_⟩
  rw [Window.coord_place]
  filter_upwards [(Facet.left_open _ _ _).mem_nhds hu] with z hz
  intro k
  rw [← he z]
  have ha := A.left hz.1 hz.2
  have hc := (Facet.reflect_mem_ball (n i) p z r).mpr hz.1
  refine ⟨ha, hc, ?_⟩
  rw [Window.put_eq _ _ ha, Window.put_eq _ _ hc]
  exact ((congrArg W.deck (A.chart_left (⟨z, hz.1⟩, k) hz.2)).symm).trans
    (A.deck_chart ⟨z, hz.1⟩ k)

omit [Nonempty ι] in
private theorem face_face (A : W.Disk i p r) (B : W.Disk j q s) {x : W.State}
    (hi : x ∈ range (Window.facet A hw hb f).place)
    (hj : x ∈ range (Window.facet B hw hb f).place) :
    Changes (Window.facet A hw hb f) (Window.facet B hw hb f) x := by
  obtain ⟨⟨u, a⟩, rfl⟩ := hi
  obtain ⟨⟨v, b⟩, he⟩ := hj
  obtain ⟨L, c, _, _, hL⟩ := A.transition B (x := u) (y := v) (f := a) (g := b) he.symm
  refine ⟨L, c, ?_⟩
  rw [Window.coord_place]
  filter_upwards [hL] with z hz
  obtain ⟨ha, hc, hk⟩ := hz
  intro k
  refine ⟨ha, hc, ?_⟩
  rw [Window.put_eq _ _ ha, Window.put_eq _ _ hc]
  exact hk k

/-- Rigid overlap changes in position and frame, on all nine ordered
combinations of the two sheets and the unfolded facet disks. -/
theorem change (P Q : Panel W) (x : W.State)
    (hi : x ∈ range (win f h hb hw P).place)
    (hj : x ∈ range (win f h hb hw Q).place) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (b : E), ∀ᶠ z in 𝓝 ((win f h hb hw P).coord x).1,
      ∀ k : Frame E, z ∈ (win f h hb hw P).U ∧ L z + b ∈ (win f h hb hw Q).U ∧
        (win f h hb hw P).put (z, k) =
          (win f h hb hw Q).put (L z + b, Frame.map L.toLinearIsometry k) := by
  change Changes (win f h hb hw P) (win f h hb hw Q) x
  cases P <;> cases Q
  · exact identity _ hi
  · obtain ⟨u, rfl⟩ := hi
    obtain ⟨v, he⟩ := hj
    exact (W.disjoint u v he.symm).elim
  · exact front_face f h hb hw _ hi hj
  · obtain ⟨u, rfl⟩ := hi
    obtain ⟨v, he⟩ := hj
    exact (W.disjoint v u he).elim
  · exact identity _ hi
  · exact back_face f h hb hw _ hi hj
  · exact reverse hj (front_face f h hb hw _ hj hi)
  · exact reverse hj (back_face f h hb hw _ hj hi)
  · exact face_face f hb hw _ _ hi hj

end Billiards.Polytope.Wall.Panel
