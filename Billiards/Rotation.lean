import Billiards.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module


/-!
# The reflection criterion via angular meshes

In the reflection criterion, normalize the transverse components of a sequence of
normals converging to a unit vector. A compactness argument gives the second
vector in the limiting plane. Two reflections give arbitrarily fine angular
meshes in the approximating planes, so the closed orbit contains a great circle.
A mixed normal expands any subsphere to a band in the next dimension. The same
mesh argument then fills the enlarged sphere. This avoids a local-to-global
topological group argument in the dimension induction.
-/

open scoped RealInnerProductSpace InnerProductSpace Topology
open Submodule Filter Real
namespace Billiards.Reflection
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- Closure of the orbit of the selected normal, on the velocity sphere. -/
def normalOrbitClosure (n : ι → E) (i : ι) : Set E :=
  closure (Set.range fun g : reflectionGroup n => g.val (n i))

variable {n : ι → E} {i : ι} {a b : E}

theorem norm_eq_one_of_mem_orbit (hn : ∀ k, ‖n k‖ = 1)
    (ha : a ∈ normalOrbitClosure n i) : ‖a‖ = 1 := by
  have hc : IsClosed {x : E | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
  refine closure_minimal ?_ hc ha
  rintro _ ⟨g, rfl⟩
  exact (g.val.norm_map _).trans (hn i)

theorem closedAction_maps_orbit {f : E → E} (hf : f ∈ closedAction n) (i : ι) :
    Set.MapsTo f (normalOrbitClosure n i) (normalOrbitClosure n i) := by
  intro x hx
  have hc : IsClosed (normalOrbitClosure n i) := isClosed_closure
  have he : IsClosed {g : E → E | g x ∈ normalOrbitClosure n i} :=
    hc.preimage (continuous_apply x)
  refine closure_minimal ?_ he hf
  rintro _ ⟨g, rfl⟩
  refine closure_minimal ?_ (hc.preimage g.val.continuous) hx
  rintro _ ⟨k, rfl⟩
  exact subset_closure ⟨g * k, rfl⟩

/-- Polar parametrization in a plane with ordered orthonormal basis `(a,b)`. -/
def circlePoint (a b : E) (t : ℝ) : E := cos t • a + sin t • b

theorem mirror_circlePoint (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (s t : ℝ) (hs : ‖circlePoint a b s‖ = 1) :
    -mirror (circlePoint a b s) (circlePoint a b t) = circlePoint a b (2 * s - t) := by
  have hinner : ⟪circlePoint a b s, circlePoint a b t⟫ = cos (s - t) := by
    have hba : ⟪b,a⟫ = 0 := (real_inner_comm a b).trans hab
    simp [circlePoint, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ha, hb, hab, hba, cos_sub]
    ring
  have hc := two_mul_cos_mul_cos s (s - t)
  have hd := two_mul_sin_mul_cos s (s - t)
  rw [sub_sub_cancel, show s + (s - t) = 2 * s - t by ring] at hc hd
  rw [mirror_apply _ _ hs, hinner, neg_sub]
  unfold circlePoint
  rw [smul_add, smul_smul, smul_smul, mul_right_comm _ _ (cos s),
      mul_right_comm _ _ (sin s), hc, hd]
  module

/-- The orbit closure contains angle `2s - t` whenever it contains `s` and `t`. -/
theorem angle_step (hn : ∀ k, ‖n k‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) {s t : ℝ} (hs : circlePoint a b s ∈ normalOrbitClosure n i)
    (ht : circlePoint a b t ∈ normalOrbitClosure n i) :
    circlePoint a b (2 * s - t) ∈ normalOrbitClosure n i := by
  rw [← mirror_circlePoint ha hb hab s t (norm_eq_one_of_mem_orbit hn hs)]
  have haux {x y : E} (hx : x ∈ normalOrbitClosure n i) (hy : y ∈ normalOrbitClosure n i) :
      mirror x y ∈ normalOrbitClosure n i :=
    closedAction_maps_orbit (mirror_mem_of_mem_orbit_closure hn hx) i hy
  have h := haux hs ht
  have hneg := haux h h
  unfold mirror at *
  rwa [reflection_orthogonalComplement_singleton_eq_neg] at hneg

/-- Iterating the two reflections gives the mesh with step `2s`. -/
theorem angular_mesh (hn : ∀ k, ‖n k‖ = 1) (ha : a ∈ normalOrbitClosure n i)
    (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) {s : ℝ}
    (hs : circlePoint a b s ∈ normalOrbitClosure n i) (k : ℕ) :
    circlePoint a b (k * (2 * s)) ∈ normalOrbitClosure n i := by
  have hzero : circlePoint a b 0 ∈ normalOrbitClosure n i := by simpa [circlePoint] using ha
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
    have h := angle_step hn (norm_eq_one_of_mem_orbit hn ha) hb hab hs
      (angle_step hn (norm_eq_one_of_mem_orbit hn ha) hb hab hzero ih)
    rw [show 2 * s - (2 * 0 - k * (2 * s)) = (↑(k + 1) : ℝ) * (2 * s) by
      push_cast; ring] at h
    exact h

/-- Unit tangential component in the plane determined by `a` and `x`. -/
def transverse (a x : E) : E :=
  ‖x - ⟪a,x⟫ • a‖⁻¹ • (x - ⟪a,x⟫ • a)

theorem transverse_orthogonal (ha : ‖a‖ = 1) (x : E) :
    ⟪a, transverse a x⟫ = 0 := by
  simp [transverse, inner_sub_right, real_inner_smul_right, ha]

theorem polar_decomposition {x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hne : x ≠ a) (hpos : -1 < ⟪a,x⟫) :
    0 < arccos ⟪a,x⟫ ∧ ‖transverse a x‖ = 1 ∧
      circlePoint a (transverse a x) (arccos ⟪a,x⟫) = x := by
  have hlt : ⟪a,x⟫ < 1 := by
    have hq := norm_sub_sq_real a x
    rw [ha, hx] at hq
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))]
  have hnorm : ‖x - ⟪a,x⟫ • a‖ ^ 2 = 1 - ⟪a,x⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm a x,
      norm_smul, Real.norm_eq_abs, ha, hx, mul_one, sq_abs]
    ring
  have hne' : ‖x - ⟪a,x⟫ • a‖ ≠ 0 := by
    intro hzero
    rw [hzero] at hnorm
    nlinarith
  refine ⟨arccos_pos.mpr hlt, ?_, ?_⟩
  · rw [transverse, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hne']
  · rw [circlePoint, cos_arccos hpos.le hlt.le, sin_arccos, ← hnorm,
        Real.sqrt_sq (norm_nonneg _), transverse, smul_inv_smul₀ hne', add_sub_cancel]

/-- Round the target angle down to a multiple of a positive mesh tending to zero. -/
theorem mesh_tendsto {δ : ℕ → ℝ} (hpos : ∀ᶠ k in atTop, 0 < δ k)
    (hzero : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => (⌊t / δ k⌋₊ : ℝ) * δ k) atTop (𝓝 t) := by
  have hlo : Tendsto (fun k => t - δ k) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with k hk
    have hlt := (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one (t / δ k))
    rw [add_mul, one_mul] at hlt
    exact (sub_lt_iff_lt_add.mpr hlt).le
  · filter_upwards [hpos] with k hk
    exact (le_div_iff₀ hk).mp (Nat.floor_le (div_nonneg ht hk.le))

/-- Pass to the limit in a sequence of rotating planes, with angular mesh shrinking
to zero. No uniform convergence assumption on the group elements is required. -/
theorem circle_of_shrinking_angles (hn : ∀ k, ‖n k‖ = 1)
    (ha : a ∈ normalOrbitClosure n i)
    {s : ℕ → ℝ} {v : ℕ → E}
    (hs : Tendsto s atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 b))
    (hgood : ∀ᶠ j in atTop, 0 < s j ∧ ‖v j‖ = 1 ∧ ⟪a,v j⟫ = 0 ∧
      circlePoint a (v j) (s j) ∈ normalOrbitClosure n i) :
    ∀ t, circlePoint a b t ∈ normalOrbitClosure n i := by
  have hb : ‖b‖ = 1 := by
    have hc : IsClosed {x : E | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
    exact hc.mem_of_tendsto hv (hgood.mono fun _ h => h.2.1)
  have hab : ⟪a,b⟫ = 0 := by
    have hc : IsClosed {x : E | ⟪a,x⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact hc.mem_of_tendsto hv (hgood.mono fun _ h => h.2.2.1)
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : circlePoint a b t ∈ normalOrbitClosure n i := by
    let δ j := 2 * s j
    have hδ : Tendsto δ atTop (𝓝 0) := by
      simpa [δ] using (tendsto_const_nhds (x := (2 : ℝ))).mul hs
    have hδpos : ∀ᶠ j in atTop, 0 < δ j :=
      hgood.mono fun _ h => mul_pos zero_lt_two h.1
    have hmesh := mesh_tendsto hδpos hδ ht
    have hcl : IsClosed (normalOrbitClosure n i) := isClosed_closure
    have hcos := continuous_cos.continuousAt.tendsto.comp hmesh
    have hsin := continuous_sin.continuousAt.tendsto.comp hmesh
    refine hcl.mem_of_tendsto
      ((hcos.smul (tendsto_const_nhds (x := a))).add (hsin.smul hv)) ?_
    filter_upwards [hgood] with j hj
    exact angular_mesh hn ha hj.2.1 hj.2.2.1 hj.2.2.2 ⌊t / δ j⌋₊
  intro t
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := angle_step hn (norm_eq_one_of_mem_orbit hn ha) hb hab
      (hnonneg 0 le_rfl) (hnonneg (-t) (neg_nonneg.mpr ht))
    simpa using h

/-- Infinite reflection groups generated by a finite spanning family of unit normals
contain a full great circle in the closure of some normal orbit. -/
theorem exists_circle_in_normal_orbit [Finite ι] [FiniteDimensional ℝ E]
    (hn : ∀ i, ‖n i‖ = 1) (hspan : span ℝ (Set.range n) = ⊤)
    (hinf : Infinite (reflectionGroup n)) :
    ∃ (i : ι) (a b : E), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      ∀ t, circlePoint a b t ∈ normalOrbitClosure n i := by
  obtain ⟨i, u, a, hi, hu, hlim, ha, _⟩ := exists_convergent_orbit hn hspan hinf
  let s (k : ℕ) := arccos ⟪a,u k⟫
  let v (k : ℕ) := transverse a (u k)
  have hne : ∀ᶠ k in atTop, u k ≠ a := by
    rw [← Nat.cofinite_eq_atTop]
    exact hi.tendsto_cofinite.eventually (eventually_cofinite_ne a)
  have hd : Tendsto (fun k => ⟪a,u k⟫) atTop (𝓝 1) := by
    simpa [ha] using (tendsto_const_nhds (x := a)).inner (𝕜 := ℝ) hlim
  have hs : Tendsto s atTop (𝓝 0) := by simpa [s] using hd.arccos
  have hgood : ∀ᶠ k in atTop, 0 < s k ∧ ‖v k‖ = 1 ∧ ⟪a,v k⟫ = 0 ∧
      circlePoint a (v k) (s k) ∈ normalOrbitClosure n i := by
    filter_upwards [hne, hd.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with k hka hk
    have hm : u k ∈ normalOrbitClosure n i := subset_closure (hu k)
    obtain ⟨hs', hv', hp⟩ := polar_decomposition ha (norm_eq_one_of_mem_orbit hn hm) hka hk
    exact ⟨hs', hv', transverse_orthogonal ha _, hp.symm ▸ hm⟩
  have hcomp := isCompact_sphere (0 : E) 1
  have hv : ∀ᶠ k in atTop, v k ∈ Metric.sphere (0 : E) 1 := by
    filter_upwards [hgood] with k h
    simpa using h.2.1
  obtain ⟨b, hb, φ, hφ, hlim'⟩ := hcomp.tendsto_subseq' hv.frequently
  have hp : ⟪a,b⟫ = 0 := by
    have hc : IsClosed {x : E | ⟪a,x⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact hc.mem_of_tendsto hlim' (Eventually.of_forall fun _ => transverse_orthogonal ha _)
  have ha' : a ∈ normalOrbitClosure n i :=
    mem_closure_of_tendsto hlim (Eventually.of_forall hu)
  exact ⟨i, a, b, ha, by simpa using hb, hp, circle_of_shrinking_angles hn ha'
    (hs.comp hφ.tendsto_atTop) hlim' (hφ.tendsto_atTop.eventually hgood)⟩

/-- In particular, the closed velocity action contains every reflection in a
normal from this parametrized great circle. -/
theorem exists_circle_of_mirrors [Finite ι] [FiniteDimensional ℝ E]
    (hn : ∀ i, ‖n i‖ = 1) (hspan : span ℝ (Set.range n) = ⊤)
    (hinf : Infinite (reflectionGroup n)) :
    ∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      ∀ t, (mirror (circlePoint a b t) : E → E) ∈ closedAction n := by
  obtain ⟨i, a, b, ha, hb, hab, h⟩ := exists_circle_in_normal_orbit hn hspan hinf
  exact ⟨a, b, ha, hb, hab, fun t => mirror_mem_of_mem_orbit_closure hn (h t)⟩

/-- A unit vector transported by a reflection whose normal is in the already
obtained subspace stays in the same orbit closure. -/
theorem transfer_by_difference {W : Submodule ℝ E} {x y : E}
    (hn : ∀ j, ‖n j‖ = 1)
    (hW : ∀ z ∈ W, ‖z‖ = 1 → z ∈ normalOrbitClosure n i)
    (hx : x ∈ normalOrbitClosure n i) (hy : ‖y‖ = 1) (hd : x - y ∈ W) :
    y ∈ normalOrbitClosure n i := by
  by_cases he : x = y
  · exact he ▸ hx
  have hne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  let v := ‖x - y‖⁻¹ • (x - y)
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖x - y‖⁻¹ • (x - y) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ hne]
  have hg := mirror_mem_of_mem_orbit_closure hn (hW v (W.smul_mem _ hd) hv)
  have hxy := closedAction_maps_orbit hg i hx
  change mirror v x ∈ normalOrbitClosure n i at hxy
  unfold mirror v at hxy
  simp only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hne)),
    reflection_sub ((norm_eq_one_of_mem_orbit hn hx).trans hy.symm)] at hxy
  exact hxy

/-- A mixed generator expands a subsphere to a band. The scalar coordinate
`s` in the direction of the added normal need only be sufficiently small. -/
theorem band_of_mixed_mirror {W : Submodule ℝ E} {e d : E} (j : ι)
    (hn : ∀ k, ‖n k‖ = 1)
    (hW : ∀ z ∈ W, ‖z‖ = 1 → z ∈ normalOrbitClosure n i)
    (he : e ∈ W) (hu : ‖e‖ = 1) (hne : ⟪n j,e⟫ = 0)
    (hd : d ∈ W) (hed : ⟪e,d⟫ = 0) (hnd : ⟪n j,d⟫ = 1 / 2)
    {y : E} {s : ℝ} (hy : ‖y‖ = 1) (hw : y - s • n j ∈ W) (hs : ‖s • d‖ ≤ 1) :
    y ∈ normalOrbitClosure n i := by
  let r := √(1 - ‖s • d‖ ^ 2)
  let z := r • e - s • d
  have hz : z ∈ W := W.sub_mem (W.smul_mem _ he) (W.smul_mem _ hd)
  have hr : r ^ 2 = 1 - ‖s • d‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg (s • d)])
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      unfold z
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hed,
        norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, hr]
      ring
    nlinarith [norm_nonneg z]
  have hm : mirror (n j) z = z + s • n j := by
    rw [mirror_apply _ _ (hn j)]
    have hdbl : 2 * ⟪n j,z⟫ = -s := by
      unfold z
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hne, hnd]
      ring
    rw [hdbl, neg_smul, sub_neg_eq_add]
  have hg : (mirror (n j) : E → E) ∈ closedAction n :=
    subset_closure ⟨⟨_, Subgroup.subset_closure ⟨j, rfl⟩⟩, rfl⟩
  apply transfer_by_difference hn hW (closedAction_maps_orbit hg i (hW z hz hnorm)) hy
  rw [hm, show z + s • n j - y = z - (y - s • n j) by abel]
  exact W.sub_mem hz hw

theorem circlePoint_unit (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (t : ℝ) : ‖circlePoint a b t‖ = 1 := by
  have hs : ‖circlePoint a b t‖ ^ 2 = 1 := by
    unfold circlePoint
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hab,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb, mul_one, mul_one,
      sq_abs, sq_abs]
    linarith [cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (circlePoint a b t)]

/-- Propagating the band by tiny angular meshes covers every great circle
through `e` in the enlarged space. -/
theorem enlarged_circle {W : Submodule ℝ E} {e d : E} (j : ι)
    (hn : ∀ k, ‖n k‖ = 1)
    (hW : ∀ z ∈ W, ‖z‖ = 1 → z ∈ normalOrbitClosure n i)
    (he : e ∈ W) (hu : ‖e‖ = 1) (hne : ⟪n j,e⟫ = 0)
    (hd : d ∈ W) (hed : ⟪e,d⟫ = 0) (hnd : ⟪n j,d⟫ = 1 / 2)
    (hv : b ∈ W ⊔ (ℝ ∙ n j)) (hb : ‖b‖ = 1) (heb : ⟪e,b⟫ = 0) :
    ∀ t, circlePoint e b t ∈ normalOrbitClosure n i := by
  obtain ⟨w, hw, z, hz, heq⟩ := mem_sup.mp hv
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
  let s (k : ℕ) := (k : ℝ)⁻¹
  have hs : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply circle_of_shrinking_angles hn (hW e he hu) hs (tendsto_const_nhds (x := b))
  have hl : Tendsto (fun k => ‖(sin (s k) * c) • d‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((continuous_sin.continuousAt.tendsto.comp hs).mul (tendsto_const_nhds (x := c))).smul
        (tendsto_const_nhds (x := d))).norm
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with k hk hk'
  refine ⟨by unfold s; positivity, hb, heb, ?_⟩
  apply band_of_mixed_mirror j hn hW he hu hne hd hed hnd
    (circlePoint_unit hu hb heb _) _ (le_of_lt hk)
  rw [circlePoint, ← heq, smul_add, smul_smul, ← add_assoc, add_sub_cancel_right]
  exact W.add_mem (W.smul_mem _ he) (W.smul_mem _ hw)

/-- Fill the first plane from its trigonometric parametrization. -/
theorem first_plane (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (h : ∀ t, circlePoint a b t ∈ normalOrbitClosure n i)
    (x : E) (hx : x ∈ (ℝ ∙ a) ⊔ (ℝ ∙ b)) (hu : ‖x‖ = 1) :
    x ∈ normalOrbitClosure n i := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨d, rfl⟩ := mem_span_singleton.mp hz
  have hsq := norm_add_sq_real (c • a) (d • b)
  rw [hu, real_inner_smul_left, real_inner_smul_right, hab, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, ha, hb, mul_one, mul_one, sq_abs, sq_abs] at hsq
  have hc := cos_arccos (x := c) (by nlinarith [sq_nonneg d]) (by nlinarith [sq_nonneg d])
  have hd : sin (arccos c) = |d| := by
    rw [sin_arccos, show 1 - c^2 = d^2 by linarith, sqrt_sq_eq_abs]
  rcases le_total 0 d with hp | hp
  · simpa [circlePoint, hc, hd, abs_of_nonneg hp] using h (arccos c)
  · simpa [circlePoint, hc, hd, abs_of_nonpos hp] using h (-arccos c)

/-- An orthonormal pair supplies a unit vector perpendicular to the next normal. -/
theorem exists_perpendicular {W : Submodule ℝ E} (ha : a ∈ W) (hb : b ∈ W)
    (hua : ‖a‖ = 1) (hub : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (x : E) :
    ∃ e ∈ W, ‖e‖ = 1 ∧ ⟪x,e⟫ = 0 := by
  by_cases h : ⟪x,a⟫ = 0
  · exact ⟨a, ha, hua, h⟩
  let v := b - (⟪x,b⟫ / ⟪x,a⟫) • a
  have hv : v ≠ 0 := by
    have hvb : ⟪v,b⟫ = 1 := by simp [v, inner_sub_left, real_inner_smul_left, hab, hub]
    intro hv
    simp [hv] at hvb
  refine ⟨‖v‖⁻¹ • v, W.smul_mem _ (W.sub_mem hb (W.smul_mem _ ha)), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · have hvx : ⟪x,v⟫ = 0 := by
      rw [show v = b - _ • a from rfl, inner_sub_right, real_inner_smul_right,
        div_mul_cancel₀ _ h, sub_self]
    rw [real_inner_smul_right, hvx, mul_zero]

theorem enlarge {W : Submodule ℝ E} {e : E} (j : ι)
    (hn : ∀ k, ‖n k‖ = 1)
    (hW : ∀ z ∈ W, ‖z‖ = 1 → z ∈ normalOrbitClosure n i)
    (he : e ∈ W) (hu : ‖e‖ = 1) (hne : ⟪n j,e⟫ = 0)
    (hm : n j ∉ Wᗮ) (x : E) (hx : x ∈ W ⊔ (ℝ ∙ n j)) (hux : ‖x‖ = 1) :
    x ∈ normalOrbitClosure n i := by
  by_cases hxw : x ∈ W
  · exact hW _ hxw hux
  rw [mem_orthogonal'] at hm
  push Not at hm
  obtain ⟨w, hw, hw'⟩ := hm
  let d := ((1 / 2) / ⟪n j,w⟫) • (w - ⟪e,w⟫ • e)
  have hd : d ∈ W := W.smul_mem _ (W.sub_mem hw (W.smul_mem _ he))
  have hed : ⟪e,d⟫ = 0 := by simp [d, inner_sub_right, real_inner_smul_right, hu]
  have hnd : ⟪n j,d⟫ = 1 / 2 := by
    simp [d, inner_sub_right, real_inner_smul_right, hne, div_mul_cancel₀ _ hw']
  have hpos : -1 < ⟪e,x⟫ := by
    have hneq : e + x ≠ 0 := fun eq => hxw ((eq_neg_of_add_eq_zero_right eq).symm ▸ W.neg_mem he)
    have hq := norm_add_sq_real e x
    rw [hu,hux] at hq
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hneq)]
  obtain ⟨_, hv, hp⟩ := polar_decomposition hu hux (fun h => hxw (h ▸ he)) hpos
  have hmem : transverse e x ∈ W ⊔ (ℝ ∙ n j) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (mem_sup_left (W.smul_mem _ he)))
  exact hp ▸ enlarged_circle j hn hW he hu hne hd hed hnd hmem hv
    (transverse_orthogonal hu _) (arccos ⟪e,x⟫)

/-- The closed orbit fills the whole sphere. The induction is on strict enlargement
of subspaces in finite dimension, starting at the limiting two-plane. -/
theorem exists_full_orbit [Finite ι] [FiniteDimensional ℝ E] (hn : ∀ j, ‖n j‖ = 1)
    (hspan : span ℝ (Set.range n) = ⊤) (hinf : Infinite (reflectionGroup n))
    (hc : (facetGraph n).Connected) :
    ∃ i, ∀ x : E, ‖x‖ = 1 → x ∈ normalOrbitClosure n i := by
  obtain ⟨i, a, b, ha, hb, hab, h⟩ := exists_circle_in_normal_orbit hn hspan hinf
  letI : Nonempty ι := ⟨i⟩
  let P (W : Submodule ℝ E) :=
    a ∈ W ∧ b ∈ W ∧ ∀ z ∈ W, ‖z‖ = 1 → z ∈ normalOrbitClosure n i
  have hex : ∃ W, P W :=
    ⟨(ℝ ∙ a) ⊔ (ℝ ∙ b), mem_sup_left (mem_span_singleton_self _),
      mem_sup_right (mem_span_singleton_self _), first_plane ha hb hab h⟩
  obtain ⟨W, ⟨hwa, hwb, hW⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT P id hex
  have hinv : ∀ g ∈ reflectionGroup n, Set.MapsTo g W W := by
    rw [invariant_iff_generators]
    intro j
    rw [mirror_invariant_iff (hn j)]
    by_cases hm : n j ∈ Wᗮ
    · exact Or.inr hm
    obtain ⟨e, he, hu, hne⟩ := exists_perpendicular hwa hwb ha hb hab (n j)
    have hP : P (W ⊔ (ℝ ∙ n j)) :=
      ⟨mem_sup_left hwa, mem_sup_left hwb, enlarge j hn hW he hu hne hm⟩
    have hle : W ⊔ (ℝ ∙ n j) ≤ W := hmax hP le_sup_left
    exact Or.inl (hle (mem_sup_right (mem_span_singleton_self _)))
  have hwne : W ≠ ⊥ := (Submodule.ne_bot_iff W).mpr
    ⟨a, hwa, norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)⟩
  have ht := ((connected_iff_irreducible hn hspan).mp hc W hinv).resolve_left hwne
  exact ⟨i, fun x hx => hW x (by rw [ht]; trivial) hx⟩

/-- Composition with a continuous isometry in the pointwise closure. -/
theorem closedAction_mul {f g : E ≃ₗᵢ[ℝ] E}
    (hf : (f : E → E) ∈ closedAction n) (hg : (g : E → E) ∈ closedAction n) :
    ((f * g : E ≃ₗᵢ[ℝ] E) : E → E) ∈ closedAction n := by
  have hcl : IsClosed (closedAction n) := isClosed_closure
  have h₁ : Continuous (fun h : E → E => h ∘ g) :=
    continuous_pi fun x => continuous_apply (g x)
  refine closure_minimal ?_ (hcl.preimage h₁) hf
  rintro _ ⟨u, rfl⟩
  have h₂ : Continuous (fun h : E → E => u.val ∘ h) :=
    continuous_pi fun x => u.val.continuous.comp (continuous_apply x)
  refine closure_minimal ?_ (hcl.preimage h₂) hg
  rintro _ ⟨v, rfl⟩
  exact subset_closure ⟨u * v, rfl⟩

/-- The implication (5) → (4), proved via the full orbit of one normal and
the generation of the orthogonal group by hyperplane reflections. -/
theorem full_of_infinite_and_connected [Finite ι] [FiniteDimensional ℝ E]
    (hn : ∀ j, ‖n j‖ = 1) (hspan : span ℝ (Set.range n) = ⊤)
    (hinf : Infinite (reflectionGroup n)) (hc : (facetGraph n).Connected)
    (g : E ≃ₗᵢ[ℝ] E) : (g : E → E) ∈ closedAction n := by
  obtain ⟨i, hall⟩ := exists_full_orbit hn hspan hinf hc
  have hid : ((1 : E ≃ₗᵢ[ℝ] E) : E → E) ∈ closedAction n := subset_closure ⟨1, rfl⟩
  have hm (x : E) : (mirror x : E → E) ∈ closedAction n := by
    by_cases hx : x = 0
    · have heq : mirror x = 1 := by
        apply LinearIsometryEquiv.ext
        intro y
        exact reflection_mem_subspace_eq_self
          (show y ∈ (ℝ ∙ x)ᗮ by rw [hx, span_zero_singleton, bot_orthogonal_eq_top]; trivial)
      rwa [heq]
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hmirror := mirror_mem_of_mem_orbit_closure hn (hall _ hu)
    unfold mirror at *
    simp only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (norm_ne_zero_iff.mpr hx)))] at hmirror
    exact hmirror
  obtain ⟨l, hlen, rfl⟩ := g.reflections_generate_dim
  clear hlen
  induction l with
  | nil => exact hid
  | cons x l ih => exact closedAction_mul (hm x) ih

/-- No extraneous maps enter the pointwise closure in finite dimension. -/
theorem closedAction_subset_orthogonal [FiniteDimensional ℝ E] :
    closedAction n ⊆ Set.range (fun g : E ≃ₗᵢ[ℝ] E => (g : E → E)) := by
  intro f hf
  have hadd (x y : E) : f (x + y) = f x + f y := by
    have hcl : IsClosed {g : E → E | g (x + y) = g x + g y} :=
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
    refine closure_minimal ?_ hcl hf
    rintro _ ⟨g, rfl⟩
    exact map_add g.val x y
  have hsmul (c : ℝ) (x : E) : f (c • x) = c • f x := by
    have hcl : IsClosed {g : E → E | g (c • x) = c • g x} :=
      isClosed_eq (continuous_apply _) (continuous_const.smul (continuous_apply _))
    refine closure_minimal ?_ hcl hf
    rintro _ ⟨g, rfl⟩
    exact map_smul g.val c x
  have hnorm (x : E) : ‖f x‖ = ‖x‖ := by
    have hcl : IsClosed {g : E → E | ‖g x‖ = ‖x‖} :=
      isClosed_eq (continuous_apply _).norm continuous_const
    refine closure_minimal ?_ hcl hf
    rintro _ ⟨g, rfl⟩
    exact g.val.norm_map x
  let L : E →ₗᵢ[ℝ] E :=
    { toFun := f, map_add' := hadd, map_smul' := hsmul, norm_map' := hnorm }
  exact ⟨L.toLinearIsometryEquiv rfl, rfl⟩

/-- The reflection criterion for a nonempty bounded intersection of finitely many
half-spaces in real dimension at least two. These equivalences concern the
velocity representation alone, independently of any billiard spectral theorem. -/
theorem reflection_criterion [Finite ι] [Nonempty ι] [FiniteDimensional ℝ E]
    (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1) {c : ι → ℝ}
    (hne : {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}) :
    (SphereTransitive n ↔
      closedAction n = Set.range (fun g : E ≃ₗᵢ[ℝ] E => (g : E → E))) ∧
    (SphereTransitive n ↔ Infinite (reflectionGroup n) ∧ (facetGraph n).Connected) := by
  have hf := infinite_and_connected_of_transitive hn hdim
  have hg := full_of_infinite_and_connected hn (span_eq_top_of_bounded hne hb)
  refine ⟨⟨fun ht => Set.Subset.antisymm closedAction_subset_orthogonal ?_,
    fun he => transitive_of_full ?_⟩, ⟨hf, fun h => transitive_of_full (hg h.1 h.2)⟩⟩
  · rintro _ ⟨g, rfl⟩
    exact hg (hf ht).1 (hf ht).2 g
  · intro g
    rw [he]
    exact ⟨g, rfl⟩

end

end Billiards.Reflection
