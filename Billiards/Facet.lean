import Billiards.Interior

/-!
# Euclidean unfolding across a single facet

At a point lying on exactly one supporting hyperplane the other half-space
constraints are strict on some ball. Reflection across the active hyperplane
identifies the two open half-balls by a volume-preserving affine isometry.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
open Billiards.Reflection

namespace Billiards.Polytope.Facet

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ} {j : ι} {p x u : E} {r : ℝ}

/-- Reflection in the affine hyperplane through `p` normal to `u`. -/
def reflect (u p : E) : E ≃ᵃⁱ[ℝ] E :=
  ((AffineIsometryEquiv.vaddConst ℝ p).symm.trans
    (mirror u).toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ p)

theorem reflect_apply (u p x : E) :
    reflect u p x = mirror u (x - p) + p := rfl

theorem reflect_involutive (u p : E) : Function.Involutive (reflect u p) := by
  intro x
  rw [reflect_apply, reflect_apply, add_sub_cancel_right, mirror,
    Submodule.reflection_reflection, sub_add_cancel]

theorem reflect_fixed (hu : ‖u‖ = 1) (hx : ⟪u, x⟫ = ⟪u, p⟫) : reflect u p x = x := by
  rw [reflect_apply, mirror_apply _ _ hu, inner_sub_right, hx]
  simp

theorem reflect_normal (hu : ‖u‖ = 1) (p x : E) :
    ⟪u, reflect u p x⟫ = 2 * ⟪u, p⟫ - ⟪u, x⟫ := by
  rw [reflect_apply, mirror_apply _ _ hu, inner_add_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu, inner_sub_right]
  ring

theorem reflect_mem_ball (u p x : E) (r : ℝ) :
    reflect u p x ∈ ball p r ↔ x ∈ ball p r := by
  rw [mem_ball, reflect_apply, dist_add_self_left, (mirror u).norm_map, mem_ball,
    dist_eq_norm]

/-- The spatial change of coordinates induces exactly the linear reflection
on tangent velocities. -/
theorem reflect_derivative (u p x : E) :
    HasFDerivAt (reflect u p) (mirror u).toContinuousLinearEquiv.toContinuousLinearMap x :=
  (reflect u p).toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt

theorem reflect_preserving [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u p : E) : MeasurePreserving (reflect u p) volume volume :=
  (measurePreserving_add_right volume p).comp
    ((mirror u).measurePreserving.comp (measurePreserving_sub_right volume p))

/-- A ball with only one effective supporting inequality. -/
structure Patch (Ω : Set E) (u p : E) (r : ℝ) : Prop where
  unit : ‖u‖ = 1
  pos : 0 < r
  halfspace : ∀ x ∈ ball p r, x ∈ Ω ↔ ⟪u, x⟫ ≤ ⟪u, p⟫

/-- A point where only constraint `j` is active admits a patch. -/
theorem exists_patch [Finite ι] (hΩ : Ω = {x : E | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hu : ‖n j‖ = 1) (hp : ⟪n j, p⟫ = c j)
    (ho : ∀ i, i ≠ j → ⟪n i, p⟫ < c i) : ∃ r, Patch Ω (n j) p r := by
  let W := ⋂ i : {k // k ≠ j}, {x : E | ⟪n i.val, x⟫ < c i.val}
  have hw : IsOpen W := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hpw : p ∈ W := mem_iInter.mpr fun i => ho i.val i.property
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds hpw)
  refine ⟨r, hu, hr, ?_⟩
  intro x hx
  rw [hp, hΩ, mem_setOf_eq]
  refine ⟨fun h => h j, fun h i => ?_⟩
  by_cases hij : i = j
  · subst i
    exact h
  · exact le_of_lt (mem_iInter.mp (hs hx) ⟨i, hij⟩)

/-- A short displacement in the unit normal direction stays in the ball. -/
private theorem step_mem (hu : ‖u‖ = 1) (p : E) (hr : 0 < r) :
    (r / 2) • u + p ∈ ball p r := by
  rw [mem_ball, dist_add_self_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_of_pos (half_pos hr)]
  exact half_lt_self hr

theorem strict_of_interior {b : ℝ} (hu : ‖u‖ = 1)
    (hs : ∀ y ∈ Ω, ⟪u, y⟫ ≤ b) (hx : x ∈ interior Ω) : ⟪u, x⟫ < b := by
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have h := hs _ (hsub (step_mem hu x ht))
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h
  linarith

/-- If dropping constraint `j` enlarges a full-dimensional table, the segment
from an interior point to a point of the enlargement meets its supporting
hyperplane while all the other constraints remain strict. -/
theorem exists_patch_of_irredundant [Finite ι] (hΩ : Ω = {x : E | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) (hne : (interior Ω).Nonempty)
    (hj : Ω ⊂ {y : E | ∀ i, i ≠ j → ⟪n i, y⟫ ≤ c i}) :
    ∃ p r, ⟪n j, p⟫ = c j ∧ (∀ i, i ≠ j → ⟪n i, p⟫ < c i) ∧ Patch Ω (n j) p r := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hy'⟩ := Set.exists_of_ssubset hj
  have hx' (i : ι) : ⟪n i, x⟫ < c i :=
    strict_of_interior (hn i) (fun _ hz => by rw [hΩ] at hz; exact hz i) hx
  have hyj : c j < ⟪n j, y⟫ := by
    by_contra! hle
    apply hy'
    rw [hΩ, mem_setOf_eq]
    intro i
    by_cases h : i = j
    · exact h.symm ▸ hle
    · exact hy i h
  let t := (⟪n j, y⟫ - c j) / (⟪n j, y⟫ - ⟪n j, x⟫)
  have hd := sub_pos.mpr ((hx' j).trans hyj)
  have ht : 0 < t := div_pos (sub_pos.mpr hyj) hd
  have ht' : t < 1 := (div_lt_one hd).mpr (by linarith [hx' j])
  let p := t • x + (1 - t) • y
  have hp : ⟪n j, p⟫ = c j := by
    have he : t * (⟪n j, y⟫ - ⟪n j, x⟫) = ⟪n j, y⟫ - c j := div_mul_cancel₀ _ hd.ne'
    unfold p
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  have ho (i : ι) (hi : i ≠ j) : ⟪n i, p⟫ < c i := by
    unfold p
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith only [mul_lt_mul_of_pos_left (hx' i) ht,
      mul_le_mul_of_nonneg_left (hy i hi) (sub_nonneg.mpr ht'.le)]
  obtain ⟨r, A⟩ := exists_patch hΩ (hn j) hp ho
  exact ⟨p, r, hp, ho, A⟩

def left (u p : E) (r : ℝ) : Set E :=
  ball p r ∩ {x | ⟪u, x⟫ < ⟪u, p⟫}

def right (u p : E) (r : ℝ) : Set E :=
  ball p r ∩ {x | ⟪u, p⟫ < ⟪u, x⟫}

theorem left_open (u p : E) (r : ℝ) : IsOpen (left u p r) :=
  isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)

theorem right_open (u p : E) (r : ℝ) : IsOpen (right u p r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))

namespace Patch

variable (A : Patch Ω u p r)

include A

theorem shrink {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : Patch Ω u p s :=
  ⟨A.unit, hs, fun y hy => A.halfspace y (ball_subset_ball hsr hy)⟩

theorem left_interior : left u p r = ball p r ∩ interior Ω := by
  have hs : left u p r ⊆ Ω :=
    fun y hy => (A.halfspace y hy.1).mpr (le_of_lt hy.2)
  refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) (fun y hy => ⟨hy.1, ?_⟩)
  · exact interior_maximal hs (left_open u p r) hy
  · apply strict_of_interior (Ω := ball p r ∩ Ω) A.unit (fun x hx =>
      (A.halfspace x hx.1).mp hx.2)
    rw [interior_inter, isOpen_ball.interior_eq]
    exact hy

theorem right_to_left : MapsTo (reflect u p) (right u p r) (left u p r) := by
  rintro x ⟨hx, h⟩
  refine ⟨(reflect_mem_ball _ _ _ _).mpr hx, ?_⟩
  change ⟪u, p⟫ < ⟪u, x⟫ at h
  change ⟪u, reflect u p x⟫ < ⟪u, p⟫
  rw [reflect_normal A.unit]
  linarith

theorem left_to_right : MapsTo (reflect u p) (left u p r) (right u p r) := by
  rintro x ⟨hx, h⟩
  refine ⟨(reflect_mem_ball _ _ _ _).mpr hx, ?_⟩
  change ⟪u, x⟫ < ⟪u, p⟫ at h
  change ⟪u, p⟫ < ⟪u, reflect u p x⟫
  rw [reflect_normal A.unit]
  linarith

theorem preimage_left : (reflect u p) ⁻¹' left u p r = right u p r := by
  ext y
  refine ⟨fun hy => ?_, fun hy => A.right_to_left hy⟩
  have h := A.left_to_right (x := reflect u p y) hy
  rwa [reflect_involutive u p y] at h

theorem right_nonempty : (right u p r).Nonempty := by
  refine ⟨_, step_mem A.unit p A.pos, ?_⟩
  change ⟪u, p⟫ < ⟪u, (r / 2) • u + p⟫
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, A.unit]
  linarith [A.pos]

theorem left_nonempty : (left u p r).Nonempty := by
  obtain ⟨x, hx⟩ := A.right_nonempty
  exact ⟨_, A.right_to_left hx⟩

theorem left_base : left u p r ⊆ interior Ω := by
  rw [A.left_interior]
  exact inter_subset_right

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem left_volume : 0 < volume (left u p r) :=
  (left_open u p r).measure_pos _ A.left_nonempty

theorem right_volume : 0 < volume (right u p r) :=
  (right_open u p r).measure_pos _ A.right_nonempty

theorem volume_eq : volume (right u p r) = volume (left u p r) := by
  rw [← A.preimage_left]
  exact (reflect_preserving u p).measure_preimage (left_open u p r).measurableSet.nullMeasurableSet

variable {F G : E × ↥(Metric.sphere (0 : E) 1) → ℂ}

/-- An angular chart on the unfolded ball only needs to agree with the base
observable on each open half. No values on the seam are used. -/
def toUnfolding
    (hg : Spatial.LocallyAngular volume (sphericalProbability E) G (ball p r))
    (hl : ∀ᵐ z ∂volume.prod (sphericalProbability E), z.1 ∈ left u p r → G z = F z)
    (hr : ∀ᵐ z ∂volume.prod (sphericalProbability E), z.1 ∈ right u p r →
      G z = F (reflect u p z.1, mirror u • z.2)) :
    Spatial.Unfolding volume (sphericalProbability E) F (interior Ω)
      (fun v => mirror u • v) := by
  exact ⟨ball p r, Metric.isConnected_ball A.pos, G, hg, left u p r, right u p r,
    A.left_volume.ne', A.right_volume.ne', inter_subset_left, inter_subset_left,
    A.left_base, reflect u p, fun _ hx => A.left_base (A.right_to_left hx),
    reflect_preserving u p, measurePreserving_smul _ _, hl, hr⟩

/-- The canonical continuation on the second half reflects both position
and velocity. -/
def unfolded (u p : E) (F : E × ↥(Metric.sphere (0 : E) 1) → ℂ)
    (z : E × ↥(Metric.sphere (0 : E) 1)) : ℂ :=
  if ⟪u, p⟫ < ⟪u, z.1⟫ then F (reflect u p z.1, mirror u • z.2) else F z

omit A in
theorem measurable_unfolded (u p : E) (hf : Measurable F) :
    Measurable (unfolded u p F) := by
  have hm : Measurable (fun v : ↥(Metric.sphere (0 : E) 1) => mirror u • v) :=
    (measurePreserving_smul (mirror u) (sphericalProbability E)).measurable
  apply Measurable.ite
  · exact (isOpen_lt continuous_const (continuous_const.inner continuous_fst)).measurableSet
  · exact hf.comp (((reflect_preserving u p).measurable.comp measurable_fst).prodMk
      (hm.comp measurable_snd))
  · exact hf

/-- Weak spatial equations for the canonical continuation suffice for all
the data of an unfolding, including both chart identifications. -/
def ofWeakZero [Nontrivial E] (hf : Measurable F)
    {g : E → Lp ℂ 2 (sphericalProbability E)}
    (hsec : ∀ᵐ x ∂volume, x ∈ ball p r → ∀ᵐ v ∂sphericalProbability E,
      unfolded u p F (x, v) = g x v)
    (hg : LocalConstancy.WeakZero volume (ball p r) g)
    (hi : LocallyIntegrableOn g (ball p r) volume) :
    Spatial.Unfolding volume (sphericalProbability E) F (interior Ω)
      (fun v => mirror u • v) := by
  refine A.toUnfolding (G := unfolded u p F) ?_ ?_ ?_
  · obtain ⟨a, ha⟩ := LocalConstancy.factor (measurable_unfolded u p hf)
      hsec hg hi isOpen_ball (Metric.isConnected_ball A.pos)
    intro x
    exact ⟨ball p r, a, isOpen_ball, x.property, Subset.rfl, ha⟩
  · exact ae_of_all _ fun z hz => if_neg (not_lt.mpr (le_of_lt hz.2))
  · exact ae_of_all _ fun z hz => if_pos hz.2

/-- The input chart can have any shape. Restrict it to a ball on which the
table is a half-space and its angular coefficient is common to both sides. -/
theorem nonempty_unfolding {W : Set E} (hp : p ∈ W)
    (hg : Spatial.LocallyAngular volume (sphericalProbability E) G W)
    (hl : ∀ᵐ z ∂volume.prod (sphericalProbability E), z.1 ∈ W →
      ⟪u, z.1⟫ < ⟪u, p⟫ → G z = F z)
    (hr : ∀ᵐ z ∂volume.prod (sphericalProbability E), z.1 ∈ W →
      ⟪u, p⟫ < ⟪u, z.1⟫ → G z = F (reflect u p z.1, mirror u • z.2)) :
    Nonempty (Spatial.Unfolding volume (sphericalProbability E) F (interior Ω)
      (fun v => mirror u • v)) := by
  obtain ⟨V, a, ho, hpV, hs, ha⟩ := hg ⟨p, hp⟩
  obtain ⟨t, ht, htV⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hpV)
  have hsub : ball p (min t r) ⊆ V := (ball_subset_ball (min_le_left t r)).trans htV
  have B := A.shrink (lt_min ht A.pos) (min_le_right t r)
  refine ⟨B.toUnfolding (G := G) ?_ ?_ ?_⟩
  · intro y
    exact ⟨_, a, isOpen_ball, y.property, Subset.rfl, ha.mono hsub⟩
  · exact hl.mono fun _ h hz => h (hs (hsub hz.1)) hz.2
  · exact hr.mono fun _ h hz => h (hs (hsub hz.1)) hz.2

end Patch

end Billiards.Polytope.Facet
