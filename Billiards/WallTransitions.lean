import Billiards.FrameSpace

/-!
# Rigid transitions of the developed wall disks

On the first sheet both disks use the physical coordinates. On the second
sheet the change of coordinates is the composition of the two reflections.
Shared seam points belong to one regular facet and the descriptions agree
on a neighborhood. Each identity holds for the entire frame fiber.
-/

noncomputable section

open Set Filter Topology Metric Billiards.Reflection
open scoped RealInnerProductSpace

namespace Billiards.Polytope.Wall.Disk

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E} {W : Wall Ω n} {i j : ι} {p q : E} {r s : ℝ}

private theorem affine (u p x : E) :
    Facet.reflect u p x = mirror u x + (p - mirror u p) := by
  rw [Facet.reflect_apply, map_sub]
  abel

/-- The affine reflection restricts to the developed ball. -/
def flip (u : E) (x : ↥(ball p r)) : ↥(ball p r) :=
  ⟨Facet.reflect u p x.val, (Facet.reflect_mem_ball _ _ _ _).mpr x.property⟩

variable [Fintype ι] (A : W.Disk i p r) (B : W.Disk j q s)

/-- Even at a point of contact the sheet involution reflects the position
and both columns of the frame in the same developed coordinates. -/
theorem deck_chart (x : ↥(ball p r)) (f : Frame E) :
    W.deck (A.chart (x, f)) = A.chart (flip (n i) x, Frame.reflect (n i) f) := by
  have hn : ⟪n i, (flip (n i) x).val⟫ = 2 * ⟪n i, p⟫ - ⟪n i, x.val⟫ :=
    Facet.reflect_normal A.patch.unit p x.val
  rcases lt_trichotomy ⟪n i, x.val⟫ ⟪n i, p⟫ with h | h | h
  · have hr : ⟪n i, p⟫ < ⟪n i, (flip (n i) x).val⟫ := by linarith
    rw [A.chart_left _ h, W.deck_first, A.chart_right _ hr]
    apply congrArg W.second
    exact Prod.ext (Subtype.ext (Facet.reflect_involutive _ _ _).symm) (reflect_twice _ _).symm
  · have he : flip (n i) x = x := Subtype.ext (Facet.reflect_fixed A.patch.unit h)
    rw [he, A.chart_middle _ h, A.chart_middle _ h, W.deck_onFace]
  · have hl : ⟪n i, (flip (n i) x).val⟫ < ⟪n i, p⟫ := by linarith
    rw [A.chart_right _ h, W.deck_second, A.chart_left _ hl]
    rfl

/-- A disk is paired with itself by the affine wall reflection. -/
theorem paired :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (b : E), ∀ x : ↥(ball p r), ∃ h : Q x.val + b ∈ ball p r,
      ∀ f, W.deck (A.chart (x, f)) =
        A.chart (⟨Q x.val + b, h⟩, Frame.map Q.toLinearIsometry f) := by
  refine ⟨mirror (n i), p - mirror (n i) p, fun x => ?_⟩
  have he : (flip (n i) x).val = mirror (n i) x.val + (p - mirror (n i) p) := affine _ _ _
  refine ⟨he ▸ (flip (n i) x).property, fun f => ?_⟩
  rw [A.deck_chart]
  exact congrArg A.chart (Prod.ext (Subtype.ext he) rfl)

variable {x : ↥(ball p r)} {y : ↥(ball q s)} {f g : Frame E}

/-- On the original sheet equality of states forces the identity transition. -/
theorem overlap_left (he : A.chart (x, f) = B.chart (y, g))
    (hl : ⟪n i, x.val⟫ < ⟪n i, p⟫) :
    ⟪n j, y.val⟫ < ⟪n j, q⟫ ∧ x.val = y.val ∧ f = g := by
  letI : Nonempty ι := ⟨i⟩
  have hne : ⟪n j, y.val⟫ ≠ ⟪n j, q⟫ := by
    intro hm
    have hs := (B.chart_seam (y, g)).mpr hm
    rw [← he, A.chart_left _ hl] at hs
    exact W.first_off _ hs
  rw [A.chart_left _ hl] at he
  rcases hne.lt_or_gt with h | h
  · rw [B.chart_left _ h] at he
    have hxy : x.val = y.val := congrArg W.position he
    refine ⟨h, hxy, Subtype.ext ?_⟩
    have hv : height Ω x.val • f.val = height Ω y.val • g.val :=
      congrArg (fun u : W.State => u.val.2.1) he
    rw [← hxy] at hv
    exact smul_right_injective (E × E) (W.height_pos (A.left x.property hl)).ne' hv
  · rw [B.chart_right _ h] at he
    exact (W.disjoint _ _ he).elim

/-- On the other sheet unfold first through the old wall and then through
the new wall. Both columns transform by the linear parts in the same order. -/
theorem overlap_right (he : A.chart (x, f) = B.chart (y, g))
    (hr : ⟪n i, p⟫ < ⟪n i, x.val⟫) :
    ⟪n j, q⟫ < ⟪n j, y.val⟫ ∧
    y.val = Facet.reflect (n j) q (Facet.reflect (n i) p x.val) ∧
    g = Frame.reflect (n j) (Frame.reflect (n i) f) := by
  have hd := congrArg W.deck he
  rw [A.deck_chart, B.deck_chart] at hd
  have hl : ⟪n i, (flip (n i) x).val⟫ < ⟪n i, p⟫ :=
    (A.patch.right_to_left (show x.val ∈ Facet.right (n i) p r from ⟨x.property, hr⟩)).2
  obtain ⟨hy, hxy, hf⟩ := A.overlap_left B hd hl
  change ⟪n j, Facet.reflect (n j) q y.val⟫ < ⟪n j, q⟫ at hy
  rw [Facet.reflect_normal B.patch.unit] at hy
  refine ⟨by linarith, ?_, ?_⟩
  · change Facet.reflect (n i) p x.val = Facet.reflect (n j) q y.val at hxy
    rw [hxy, Facet.reflect_involutive]
  · rw [hf, reflect_twice]

/-- Regular seams for distinct facets are disjoint. On a common seam both
disks use exactly the same position, frame and supporting hyperplane. -/
theorem overlap_middle (he : A.chart (x, f) = B.chart (y, g))
    (hm : ⟪n i, x.val⟫ = ⟪n i, p⟫) :
    i = j ∧ x.val = y.val ∧ f = g ∧ ⟪n i, p⟫ = ⟪n j, q⟫ := by
  have hs := (A.chart_seam (x, f)).mpr hm
  rw [he] at hs
  have hn : ⟪n j, y.val⟫ = ⟪n j, q⟫ := (B.chart_seam (y, g)).mp hs
  rw [A.chart_middle _ hm, B.chart_middle _ hn] at he
  have hxy : x.val = y.val := congrArg W.position he
  have hx := A.middle _ x.property hm
  have hy := B.middle _ y.property hn
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (W.separate i j hne) hx (subset_closure (hxy.symm ▸ hy))
  have hf : W.positive x.val f = W.positive y.val g := congrArg Subtype.val he
  rw [← hxy] at hf
  refine ⟨hij, hxy, W.face_injective hx hf, ?_⟩
  rw [← hm, ← hn, hxy, hij]

/-- When both centers lie in the same wall, the two formulas agree on the
entire intersection of the balls, including points on either side. -/
theorem same_plane (C : W.Disk i q s) (h : ⟪n i, p⟫ = ⟪n i, q⟫)
    (z : E) (hz : z ∈ ball p r) (hw : z ∈ ball q s) (k : Frame E) :
    A.chart (⟨z, hz⟩, k) = C.chart (⟨z, hw⟩, k) := by
  have he : Facet.reflect (n i) p z = Facet.reflect (n i) q z := by
    rw [Facet.reflect_apply, Facet.reflect_apply, mirror_apply _ _ A.patch.unit,
      mirror_apply _ _ A.patch.unit, inner_sub_right, inner_sub_right, h]
    abel
  apply Subtype.ext
  simp only [chart, h, he]

/-- A single rigid coordinate change works near the overlap point for every
choice of frame. The second sheet uses the product of the two mirrors. -/
theorem transition (he : A.chart (x, f) = B.chart (y, g)) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (b : E),
      y.val = Q x.val + b ∧ g = Frame.map Q.toLinearIsometry f ∧
      ∀ᶠ z in 𝓝 x.val, ∃ hz : z ∈ ball p r, ∃ hw : Q z + b ∈ ball q s,
        ∀ k : Frame E, A.chart (⟨z, hz⟩, k) =
          B.chart (⟨Q z + b, hw⟩, Frame.map Q.toLinearIsometry k) := by
  rcases lt_trichotomy ⟪n i, x.val⟫ ⟪n i, p⟫ with hl | hm | hr
  · obtain ⟨hy, hxy, hfg⟩ := A.overlap_left B he hl
    refine ⟨LinearIsometryEquiv.refl ℝ E, 0, ?_, hfg.symm, ?_⟩
    · rw [add_zero]; exact hxy.symm
    have hq : x.val ∈ ball q s := hxy.symm ▸ y.property
    have h₁ : ∀ᶠ z in 𝓝 x.val, ⟪n i, z⟫ < ⟪n i, p⟫ :=
      ((continuous_const.inner continuous_id).tendsto _).eventually (gt_mem_nhds hl)
    have h₂ : ∀ᶠ z in 𝓝 x.val, ⟪n j, z⟫ < ⟪n j, q⟫ :=
      ((continuous_const.inner continuous_id).tendsto _).eventually
        (gt_mem_nhds (by rw [hxy]; exact hy))
    filter_upwards [isOpen_ball.mem_nhds x.property, isOpen_ball.mem_nhds hq, h₁, h₂]
      with z hz hw hA hB
    refine ⟨hz, by simpa using hw, fun k => ?_⟩
    simp only [add_zero]
    rw [A.chart_left _ hA, B.chart_left _ hB]
    rfl
  · obtain ⟨hij, hxy, hfg, hplane⟩ := A.overlap_middle B he hm
    subst j
    refine ⟨LinearIsometryEquiv.refl ℝ E, 0, ?_, hfg.symm, ?_⟩
    · rw [add_zero]; exact hxy.symm
    have hq : x.val ∈ ball q s := hxy.symm ▸ y.property
    filter_upwards [isOpen_ball.mem_nhds x.property, isOpen_ball.mem_nhds hq] with z hz hw
    refine ⟨hz, by simpa using hw, fun k => ?_⟩
    simp only [add_zero]
    exact A.same_plane B hplane z hz hw k
  · obtain ⟨hy, hxy, hfg⟩ := A.overlap_right B he hr
    let Q := mirror (n j) * mirror (n i)
    let b := mirror (n j) (p - mirror (n i) p) + (q - mirror (n j) q)
    have hcomp (z : E) : Q z + b = Facet.reflect (n j) q (Facet.reflect (n i) p z) := by
      rw [affine, affine, map_add, add_assoc]
      rfl
    have hxy' := hxy.trans (hcomp x.val).symm
    refine ⟨Q, b, hxy', hfg, ?_⟩
    have hc : Tendsto (fun z => Q z + b) (𝓝 x.val) (𝓝 y.val) := by
      rw [hxy']
      exact (Q.continuous.add continuous_const).tendsto _
    have h₁ : ∀ᶠ z in 𝓝 x.val, ⟪n i, p⟫ < ⟪n i, z⟫ :=
      ((continuous_const.inner continuous_id).tendsto _).eventually (lt_mem_nhds hr)
    have h₂ : ∀ᶠ w in 𝓝 y.val, ⟪n j, q⟫ < ⟪n j, w⟫ :=
      ((continuous_const.inner continuous_id).tendsto _).eventually (lt_mem_nhds hy)
    filter_upwards [isOpen_ball.mem_nhds x.property, hc.eventually
      (isOpen_ball.eventually_mem y.property), h₁, hc.eventually h₂] with z hz hw hA hB
    refine ⟨hz, hw, fun k => ?_⟩
    rw [A.chart_right _ hA, B.chart_right _ hB]
    apply congrArg W.second
    apply Prod.ext
    · apply Subtype.ext
      change Facet.reflect (n i) p z = Facet.reflect (n j) q (Q z + b)
      rw [hcomp, Facet.reflect_involutive]
    · exact (reflect_twice (n j) (Frame.reflect (n i) k)).symm

/-- Disks of different regular facets can meet only away from the seam. -/
theorem overlap_off (he : A.chart (x, f) = B.chart (y, g)) (hne : i ≠ j) :
    A.chart (x, f) ∉ W.seam :=
  fun hs => hne (A.overlap_middle B he ((A.chart_seam _).mp hs)).1

/-- The rigid transition over a fixed position, with the original two
subtype points as arguments. This is the whole-fiber identity for descent. -/
theorem transition_fiber (he : A.chart (x, f) = B.chart (y, g)) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (b : E),
      y.val = Q x.val + b ∧ g = Frame.map Q.toLinearIsometry f ∧
      ∀ k : Frame E, A.chart (x, k) = B.chart (y, Frame.map Q.toLinearIsometry k) := by
  obtain ⟨Q, b, hy, hg, h⟩ := A.transition B he
  obtain ⟨_, _, hk⟩ := h.self_of_nhds
  refine ⟨Q, b, hy, hg, fun k => (hk k).trans ?_⟩
  exact congrArg B.chart (Prod.ext (Subtype.ext hy.symm) rfl)

end Billiards.Polytope.Wall.Disk
