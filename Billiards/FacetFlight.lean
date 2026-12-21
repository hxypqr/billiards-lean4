import Billiards.Polyhedron

/-!
# Straight flights in an unfolded Euclidean facet disk

The base position is defined through a collision. Its derivative on either
open side determines the velocity, without choosing one at the seam.
Nonexpansion of the fold and the local arc law give the singular radius
estimate on the entire short flight.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
open Billiards.Reflection Billiards.Regular

namespace Billiards.Polytope.Facet

variable {E ι X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {u p x y v : E} {r : ℝ} {n : ι → E} {c : ι → ℝ}

/-- Oriented distance to the supporting plane when the normal is unit. -/
def height (u p x : E) : ℝ := ⟪u, x⟫ - ⟪u, p⟫

/-- Fold the whole developed disk into the physical half-space, including
the separating plane. This position is meaningful even at contact. -/
def foldPoint (u p x : E) : E :=
  if height u p x ≤ 0 then x else reflect u p x

theorem foldPoint_left (hx : height u p x ≤ 0) : foldPoint u p x = x :=
  if_pos hx

theorem foldPoint_right (hu : ‖u‖ = 1) (hx : 0 ≤ height u p x) :
    foldPoint u p x = reflect u p x := by
  rcases hx.eq_or_lt with he | ht
  · rw [foldPoint_left he.ge, reflect_fixed hu (sub_eq_zero.mp he.symm)]
  · exact if_neg ht.not_ge

theorem foldPoint_mem (P : Patch Ω u p r) (hx : x ∈ ball p r) :
    foldPoint u p x ∈ Ω := by
  rcases le_total (height u p x) 0 with h | h
  · rw [foldPoint_left h]
    exact (P.halfspace _ hx).mpr (sub_nonpos.mp h)
  · rw [foldPoint_right P.unit h]
    apply (P.halfspace _ ((reflect_mem_ball _ _ _ _).mpr hx)).mpr
    rw [reflect_normal P.unit]
    linarith [sub_nonneg.mp h]

/-- The squared distance changes by four times the product of the signed
heights when only the second point is reflected. -/
theorem dist_reflect_sq (hu : ‖u‖ = 1) (p x y : E) :
    dist x (reflect u p y) ^ 2 = dist x y ^ 2 + 4 * height u p x * height u p y := by
  have he : x - reflect u p y = x - y + (2 * height u p y) • u := by
    rw [reflect_apply, mirror_apply _ _ hu, inner_sub_right, height]
    abel
  rw [dist_eq_norm_sub, dist_eq_norm_sub, he, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm, inner_sub_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  unfold height
  ring

theorem dist_reflect_le (hu : ‖u‖ = 1) (hx : height u p x ≤ 0) (hy : 0 ≤ height u p y) :
    dist x (reflect u p y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_reflect_sq hu]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx) hy)

/-- The map is nonexpanding across the seam as well as on each side. -/
theorem foldPoint_dist (hu : ‖u‖ = 1) (p x y : E) :
    dist (foldPoint u p x) (foldPoint u p y) ≤ dist x y := by
  rcases le_total (height u p x) 0 with hx | hx <;>
    rcases le_total (height u p y) 0 with hy | hy
  · rw [foldPoint_left hx, foldPoint_left hy]
  · rw [foldPoint_left hx, foldPoint_right hu hy]
    exact dist_reflect_le hu hx hy
  · rw [foldPoint_right hu hx, foldPoint_left hy, dist_comm, dist_comm x]
    exact dist_reflect_le hu hy hx
  · rw [foldPoint_right hu hx, foldPoint_right hu hy, (reflect u p).isometry.dist_eq]

/-- Unit-speed straight flight in developed coordinates. -/
def line (x v : E) (t : ℝ) : E := x + t • v

theorem line_dist (hv : ‖v‖ = 1) (x : E) (t s : ℝ) :
    dist (line x v t) (line x v s) = |t - s| := by
  rw [line, line, dist_add_left, dist_eq_norm_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, hv, mul_one]

theorem line_height (u p x v : E) (t : ℝ) :
    height u p (line x v t) = ⟪u, v⟫ * t + height u p x := by
  unfold height line
  rw [inner_add_right, real_inner_smul_right]
  ring

theorem reflect_line (u p x v : E) (t : ℝ) :
    reflect u p (line x v t) = line (reflect u p x) (mirror u v) t := by
  rw [reflect_apply, line, add_sub_right_comm, map_add, map_smul, reflect_apply, line]
  abel

/-- This includes the distance to the actual singular skeleton, and is
valid when either sampling time is the time of impact. -/
theorem radius_lipschitz (K : Set E) (hu : ‖u‖ = 1) (p x : E) (hv : ‖v‖ = 1) (t s : ℝ) :
    |infDist (foldPoint u p (line x v t)) K - infDist (foldPoint u p (line x v s)) K| ≤
      |t - s| := by
  have h := (lipschitz_infDist_pt K).dist_le_mul
    (foldPoint u p (line x v t)) (foldPoint u p (line x v s))
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h.trans ((foldPoint_dist hu p _ _).trans_eq (line_dist hv x t s))

theorem foldPoint_interior_iff (P : Patch Ω u p r) (hx : x ∈ ball p r) :
    foldPoint u p x ∈ interior Ω ↔ height u p x ≠ 0 := by
  rcases lt_trichotomy (height u p x) 0 with h | h | h
  · rw [foldPoint_left h.le]
    exact iff_of_true (P.left_base ⟨hx, sub_neg.mp h⟩) h.ne
  · rw [foldPoint_left h.le]
    refine iff_of_false (fun hi => ?_) (not_not.mpr h)
    have hl : x ∈ left u p r := by rw [P.left_interior]; exact ⟨hx, hi⟩
    exact h.not_lt (sub_neg.mpr hl.2)
  · rw [foldPoint_right P.unit h.le]
    exact iff_of_true (P.left_base (P.right_to_left ⟨hx, sub_pos.mp h⟩)) h.ne'

theorem line_deriv (x v : E) (t : ℝ) : HasDerivAt (line x v) v t := by
  unfold line
  simpa only [one_smul, id_eq] using ((hasDerivAt_id' t).smul_const v).const_add x

/-- Near zero, a lifted orbit projects either to an interior straight
segment or to the fold of a straight segment in one facet disk. This is
a condition only on the base path, including at impact. -/
def StraightAt (Ω : Set E) (n : ι → E) (γ : ℝ → E) : Prop :=
  (∃ x v : E, ‖v‖ = 1 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t = line x v t ∧ γ t ∈ interior Ω) ∨
  ∃ (j : ι) (p : E) (r : ℝ) (x v : E), Patch Ω (n j) p r ∧ ‖v‖ = 1 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), line x v t ∈ ball p r ∧ γ t = foldPoint (n j) p (line x v t)

variable {γ : ℝ → E}

/-- The true base path gives the one-Lipschitz estimate, even at a seam. -/
theorem StraightAt.radius (h : StraightAt Ω n γ) (K : Set E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |infDist (γ t) K - infDist (γ 0) K| ≤ |t| := by
  rcases h with ⟨x, v, hv, h⟩ | ⟨i, p, r, x, v, P, hv, h⟩
  · filter_upwards [h] with t ht
    have hd := (lipschitz_infDist_pt K).dist_le_mul (γ t) (γ 0)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ht.1, h.self_of_nhds.1,
      line_dist hv, sub_zero] at hd
    rwa [ht.1, h.self_of_nhds.1]
  · filter_upwards [h] with t ht
    rw [ht.2, h.self_of_nhds.2]
    simpa using radius_lipschitz K P.unit p x hv t 0

/-- The affine contact law and the specular velocities follow by
differentiating the two open sides of the folded base path. -/
theorem StraightAt.velocity (h : StraightAt Ω n γ) {d : ℝ → E}
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ interior Ω → HasDerivAt γ (d t) t) :
    ∃ (m b : ℝ) (u v : E), (b = 0 → ∃ i, v = mirror (n i) u) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (γ t ∉ interior Ω ↔ m * t + b = 0) ∧
        (m * t + b < 0 → d t = u) ∧ (0 < m * t + b → d t = v) := by
  rcases h with ⟨x, v, _, h⟩ | ⟨i, p, r, x, v, P, _, h⟩
  · refine ⟨0, 1, v, v, fun he => (one_ne_zero he).elim, ?_⟩
    filter_upwards [h, h.eventually_nhds, hd] with t ht he ht'
    have hv := (ht' ht.2).unique
      ((line_deriv x v t).congr_of_eventuallyEq (he.mono fun _ hs => hs.1))
    simp [ht.2, hv]
  · let m := ⟪n i, v⟫
    let b := height (n i) p x
    have hc : Continuous (fun t : ℝ => m * t + b) := by fun_prop
    refine ⟨m, b, v, mirror (n i) v, fun _ => ⟨i, rfl⟩, ?_⟩
    filter_upwards [h, h.eventually_nhds, hd] with t ht he ht'
    have hi : γ t ∈ interior Ω ↔ m * t + b ≠ 0 := by
      rw [ht.2, foldPoint_interior_iff P ht.1, line_height]
    refine ⟨by rw [hi, not_not], fun hl => ?_, fun hr => ?_⟩
    · apply (ht' (hi.mpr hl.ne)).unique
      apply (line_deriv x v t).congr_of_eventuallyEq
      filter_upwards [he, (hc.tendsto t) (Iio_mem_nhds hl)] with s hs hs'
      rw [hs.2, foldPoint_left (by rw [line_height]; exact le_of_lt hs')]
    · apply (ht' (hi.mpr hr.ne')).unique
      apply (line_deriv (reflect (n i) p x) (mirror (n i) v) t).congr_of_eventuallyEq
      filter_upwards [he, (hc.tendsto t) (Ioi_mem_nhds hr)] with s hs hs'
      rw [hs.2, foldPoint_right P.unit (by rw [line_height]; exact le_of_lt hs'), reflect_line]

/-- Any supporting constraint active inside a facet disk has the disk's
unit normal. A displacement along the difference of two unit normals is
inward for the disk but outward for the competing constraint. -/
theorem Patch.normal_unique (P : Patch Ω u p r) (hx : x ∈ ball p r) (hxΩ : x ∈ Ω)
    {a : E} (ha : ‖a‖ = 1) (hs : ∀ y ∈ Ω, ⟪a, y⟫ ≤ ⟪a, x⟫) : a = u := by
  have hcont : Continuous (fun t : ℝ => x + t • (a - u)) := by fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • (a - u) ∈ ball p r :=
    ((hcont.tendsto 0).eventually (isOpen_ball.eventually_mem (by simpa using hx))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have ht₀ : 0 < t := ht'
  have hbound : ⟪u, a⟫ ≤ 1 := by
    simpa [ha, P.unit] using real_inner_le_norm u a
  have hy := (P.halfspace _ ht).mpr (by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, P.unit]
    nlinarith [(P.halfspace _ hx).mp hxΩ])
  have h := hs _ hy
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    ha, real_inner_comm u a] at h
  have hd : ‖a - u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ha, P.unit, real_inner_comm u a]
    have he : 1 ≤ ⟪u, a⟫ := by
      by_contra! h'
      linarith [mul_pos ht₀ (sub_pos.mpr h')]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))

theorem StraightAt.off_skeleton (h : StraightAt Ω n γ)
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty) : γ 0 ∉ skeleton Ω n c := by
  intro hmem
  obtain ⟨h₀, i, j, hij, hi, hj⟩ := (mem_skeleton_iff hΩ hn hne).mp hmem
  rcases h with ⟨x, v, _, h⟩ | ⟨k, p, r, x, v, P, _, h⟩
  · exact (Polytope.strict_of_interior hΩ hn h.self_of_nhds.2 i).ne hi
  · obtain ⟨hx, he⟩ := h.self_of_nhds
    have hb : γ 0 ∈ ball p r := by
      rw [he, foldPoint]
      split
      · exact hx
      · exact (reflect_mem_ball _ _ _ _).mpr hx
    have hu (l : ι) (hl : ⟪n l, γ 0⟫ = c l) : n l = n k := by
      refine P.normal_unique hb h₀ (hn l) fun y hy => ?_
      rw [hΩ] at hy
      rw [hl]
      exact hy l
    exact hij ((hu i hi).trans (hu j hj).symm)

/-- Positivity of the actual radius follows from local geometry, with
nonemptiness supplied by boundedness and dimension at least two. -/
theorem StraightAt.skeleton_pos [Finite ι] [FiniteDimensional ℝ E]
    (h : StraightAt Ω n γ) (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hdim : 1 < Module.finrank ℝ E) (hn : ∀ i, ‖n i‖ = 1)
    (hb : Bornology.IsBounded Ω) (hne : (interior Ω).Nonempty) :
    0 < infDist (γ 0) (skeleton Ω n c) := by
  have hc : IsClosed Ω := by
    rw [hΩ, Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hs : IsClosed (skeleton Ω n c) := by
    apply isClosed_iUnion_of_finite
    intro ij
    exact hc.inter ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
  rw [← infDist_pos_iff_notMem_closure
    (skeleton_nonempty hΩ hdim hn hb (hne.mono interior_subset)), hs.closure_eq]
  exact h.off_skeleton hΩ hn hne

/-- The radius condition in a local launch follows from the base
geometry. Local straightness is needed only at time zero at each point.
The arc rule and continuous induction cover the whole launch interval. -/
def launch [TopologicalSpace X] (base : X → E) (step : ℝ → X → X)
    (K : Set E) (scale : ℝ) (hscale : 0 < scale)
    (hpos : ∀ y, 0 < infDist (base y) K) (hz : ∀ y, step 0 y = y)
    (ha : ∀ y, Arc step {t : ℝ | |t| < scale * infDist (base y) K} (fun t => step t y))
    (h : ∀ y, StraightAt Ω n (fun t => base (step t y))) :
    Launch X (fun y => infDist (base y) K) where
  step := step
  scale := scale
  pos := hscale
  radius := hpos
  start := hz
  arc := ha
  speed y t ht := by
    let g (s : ℝ) := infDist (base (step s y)) K
    have hl (s : ℝ) (hs : |s| < scale * infDist (base y) K) :
        ∀ᶠ u in 𝓝 s, |g u - g s| ≤ |u - s| := by
      have hc : Tendsto (fun u => u - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_id.tendsto s).sub_const s
      filter_upwards [(ha y).local_eq s hs, hc.eventually ((h (step s y)).radius K)] with u he hu
      unfold g
      rw [he]
      rwa [hz] at hu
    have hg : g 0 = infDist (base y) K := by simp [g, hz]
    change |g t - infDist (base y) K| ≤ |t|
    rw [← hg]
    rcases le_total 0 t with ht' | ht'
    · rw [abs_of_nonneg ht'] at ht ⊢
      simpa using unit_speed (f := g) ht' (fun s hs =>
        hl s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt ht))
    · rw [abs_of_nonpos ht'] at ht ⊢
      rw [abs_sub_comm]
      simpa using unit_speed (f := g) ht' (fun s hs =>
        hl s (by rw [abs_of_nonpos hs.2]; exact (neg_le_neg hs.1).trans_lt ht))

/-- With the physical skeleton as singular set both radius obligations
are automatic. The arc hypothesis specifies the time interval on which
the short-step rule is defined and locally consistent. -/
def skeletonLaunch [Finite ι] [FiniteDimensional ℝ E] [TopologicalSpace X]
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hdim : 1 < Module.finrank ℝ E)
    (hn : ∀ i, ‖n i‖ = 1) (hb : Bornology.IsBounded Ω) (hne : (interior Ω).Nonempty)
    (base : X → E) (step : ℝ → X → X) (scale : ℝ) (hscale : 0 < scale)
    (hz : ∀ y, step 0 y = y)
    (ha : ∀ y, Arc step {t : ℝ | |t| < scale * infDist (base y) (skeleton Ω n c)}
      (fun t => step t y))
    (h : ∀ y, StraightAt Ω n (fun t => base (step t y))) :
    Launch X (fun y => infDist (base y) (skeleton Ω n c)) :=
  launch base step (skeleton Ω n c) scale hscale
    (fun y => by simpa only [hz] using (h y).skeleton_pos hΩ hdim hn hb hne) hz ha h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [TopologicalSpace X] {ρ : X → ℝ} {ν : Measure X}
    {L : Launch X ρ} (P : Launch.Lift L ν (phaseProbability Ω))

/-- It suffices to identify the initial velocity of a flight away from
the seam. The arc law transports this identification to all nearby times. -/
theorem law_of_straight (base : X → E) {seam : Set X}
    (hs : ∀ y, y ∈ seam ↔ base y ∉ interior Ω)
    (hv : ∀ y, base y ∈ interior Ω →
      HasDerivAt (fun t => base (L.step t y)) (P.project y).2.val 0)
    (h : ∀ y, StraightAt Ω n (fun t => base (L.step t y))) :
    FacetLaw P n seam := by
  intro y
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), base (L.step t y) ∈ interior Ω →
      HasDerivAt (fun s => base (L.step s y)) (P.project (L.step t y)).2.val t := by
    have hz : (0 : ℝ) ∈ {t : ℝ | |t| < L.scale * ρ y} := by
      simpa using mul_pos L.pos (L.radius y)
    filter_upwards [(L.arc y).opened.eventually_mem hz] with t ht hi
    have hd' := hv (L.step t y) hi
    have hh := HasDerivAt.comp_sub_const t t
      (f := fun s => base (L.step s (L.step t y))) (f' := (P.project (L.step t y)).2.val)
      (by rwa [sub_self])
    apply hh.congr_of_eventuallyEq
    exact ((L.arc y).local_eq t ht).mono fun _ he => congrArg base he
  simpa only [hs] using (h y).velocity (d := fun t => (P.project (L.step t y)).2.val) hd

variable [Finite ι] [T2Space X] [BorelSpace X] [NormalSpace X] [ν.WeaklyRegular]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] {T κ : ℝ} [Fact (0 < T)]

/-- A criterion for straight developed base paths. The radius is the
distance from the actual base, while the physical projection only needs
to agree with it off the null seam. -/
theorem criterion_of_straight (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (control : L.Control ν) (base : X → E) (hbase : Measurable base)
    (hr : ∀ y, ρ y = infDist (base y) (skeleton Ω n c))
    {seam : Set X} (hA : ν seam = 0)
    (hs : ∀ y, y ∈ seam ↔ base y ∉ interior Ω)
    (hp : ∀ y ∉ seam, (P.project y).1.val = base y)
    (hv : ∀ y, base y ∈ interior Ω →
      HasDerivAt (fun t => base (L.step t y)) (P.project y).2.val 0)
    (h : ∀ y, StraightAt Ω n (fun t => base (L.step t y)))
    (hκ : 0 ≤ κ) {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : ∀ d : Koopman.Dynamics ν L.flow,
      Smoothing (d.flow 0) (Cutoff.projection ν (show Measurable ρ from by
        rw [funext hr]
        exact (continuous_infDist_pt _).measurable.comp hbase) κ) 0 R)
    (atlas : ∀ d, CoreAtlas n Ω P.folding (M d).core) :
    Criterion n Ω P.physical := by
  have hm : Measurable ρ := by
    rw [funext hr]
    exact (continuous_infDist_pt _).measurable.comp hbase
  refine criterion_of_launch P hdim hn hΩ hne hb control hm ?_ hA
    (law_of_straight P base hs hv h) hκ M atlas
  have he : ∀ᵐ y ∂ν, y ∉ seam := by simpa [ae_iff] using hA
  filter_upwards [he] with y hy
  rw [hp y hy, hr]

end Billiards.Polytope.Facet
