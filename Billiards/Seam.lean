import Billiards.Double

/-!
# Straight geodesics crossing a seam of the polygonal double

In an oriented disk the signed height is the imaginary coordinate.
We develop a unit-speed line in that frame and fold by taking the
absolute value of the height. The resulting normal speed identifies
tangencies. The two sides use the actual sheet embeddings, with no
choice of physical direction required on the seam.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Billiards.Polygon.Double

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {Ω : Set ℂ} {b : ℝ}
  {X : Type*} [MeasurableSpace X] {D : Sheets Ω X} {T : Table Ω}
  {M : Set X} {x : X} {z : ℂ} {v : Direction}

namespace Seam

/-- Velocity expressed in coordinates whose real axis follows the edge. -/
def localVelocity (b : ℝ) (v : Direction) : ℂ :=
  conj (velocity (b : Direction)) * velocity v

theorem norm_localVelocity (b : ℝ) (v : Direction) : ‖localVelocity b v‖ = 1 := by
  simp [localVelocity, norm_velocity]

theorem normal_speed (b : ℝ) (v : Direction) :
    (localVelocity b v).im = inner ℝ (velocity v) (normal b) := by
  rw [localVelocity, velocity_coe, Complex.inner, normal]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The developed geodesic in edge coordinates, with fixed angle v. -/
def line (b : ℝ) (z : ℂ) (v : Direction) (t : ℝ) : ℂ := z + t • localVelocity b v

theorem height (b : ℝ) (z : ℂ) (v : Direction) (t : ℝ) :
    (line b z v t).im = (localVelocity b v).im * t + z.im := by
  rw [line, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, add_comm, mul_comm]

theorem line_dist (b : ℝ) (z : ℂ) (v : Direction) (t u : ℝ) :
    dist (line b z v t) (line b z v u) = |t - u| := by
  rw [line, line, dist_add_left, dist_eq_norm_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, norm_localVelocity, mul_one]

/-- Return to the original Cartesian coordinates. -/
def frame (b : ℝ) (w z : ℂ) : ℂ := velocity (b : Direction) * z + w

theorem frame_line (b : ℝ) (w z : ℂ) (v : Direction) (t : ℝ) :
    frame b w (line b z v t) = frame b w z + t • velocity v := by
  unfold frame line localVelocity
  rw [mul_add, mul_smul_comm, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_velocity]
  simp [add_right_comm]

/-- The reflected base point in the closed upper half-plane. -/
def upper (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem upper_of_nonneg (h : 0 ≤ z.im) : upper z = z := by
  simp [upper, abs_of_nonneg h]

theorem upper_of_nonpos (h : z.im ≤ 0) : upper z = conj z := by
  apply Complex.ext <;> simp [upper, abs_of_nonpos h]

theorem upper_nonexpanding (z y : ℂ) : dist (upper z) (upper y) ≤ dist z y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, upper,
    ← sq, add_le_add_iff_left]
  exact sq_le_sq.mpr (abs_abs_sub_abs_le _ _)

/-- The folded position is defined even at impact, where the physical
phase-space projection to interior points has no intrinsic value. -/
def folded (b : ℝ) (w z : ℂ) (v : Direction) (t : ℝ) : ℂ :=
  frame b w (upper (line b z v t))

theorem folded_dist (b : ℝ) (w z : ℂ) (v : Direction) (t u : ℝ) :
    dist (folded b w z v t) (folded b w z v u) ≤ |t - u| := by
  unfold folded frame
  rw [dist_add_right, dist_eq_norm_sub, ← mul_sub, norm_mul, norm_velocity, one_mul,
    ← dist_eq_norm_sub]
  exact (upper_nonexpanding _ _).trans_eq (line_dist b z v t u)

/-- Euclidean distance to any vertex set is 1-Lipschitz along the segment,
including when the two sample times straddle a collision. -/
theorem radius_lipschitz (V : Set ℂ) (b : ℝ) (w z : ℂ) (v : Direction) (t u : ℝ) :
    |Metric.infDist (folded b w z v t) V - Metric.infDist (folded b w z v u) V| ≤
      |t - u| := by
  have h := (Metric.lipschitz_infDist_pt V).dist_le_mul
    (folded b w z v t) (folded b w z v u)
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h.trans (folded_dist _ _ _ _ _ _)

/-- The reflected side of the developed line has exactly the Cartesian
elastic velocity. -/
theorem reflect_localVelocity (b : ℝ) (v : Direction) :
    velocity (b : Direction) * conj (localVelocity b v) = velocity (reflect b v) := by
  have hn : velocity (b : Direction) * Complex.I = normal b := by
    rw [velocity_coe]
    apply Complex.ext <;> simp [normal]
  have hc (y : ℂ) : conj y = y - (2 * y.im) • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
    ring
  rw [hc, mul_sub, mul_smul_comm, hn, normal_speed, velocity_reflect, localVelocity,
    ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_velocity]
  simp

theorem folded_above {t : ℝ} (w : ℂ) (ht : 0 ≤ (line b z v t).im) :
    folded b w z v t = frame b w z + t • velocity v := by
  rw [folded, upper_of_nonneg ht, frame_line]

theorem folded_below {t : ℝ} (w : ℂ) (ht : (line b z v t).im ≤ 0) :
    folded b w z v t = frame b w (conj z) + t • velocity (reflect b v) := by
  rw [folded, upper_of_nonpos ht, line, map_add, Complex.real_smul, map_mul,
    Complex.conj_ofReal, ← Complex.real_smul]
  unfold frame
  rw [mul_add, mul_smul_comm, reflect_localVelocity, add_right_comm]

/-- An edge disk may be centered anywhere on an open side. The chart
used to inspect an orbit need not be the disk chosen for packet tests. -/
structure Disk (Ω : Set ℂ) (b : ℝ) where
  center : ℂ
  radius : ℝ
  pos : 0 < radius
  half : ∀ z : ℂ, ‖z‖ < radius → (frame b center z ∈ interior Ω ↔ 0 < z.im)

namespace Disk

variable (W : Disk Ω b)

def edge : Edge Ω (halfDisk W.radius) b := Edge.ofDisk W.pos W.half

/-- The chart of the double agrees with the two-sheet model away from
the central line. On the line the orbit belongs to the seam itself. -/
def Represents (D : Sheets Ω X) (T : Table Ω) (M : Set X) (x : X) (z : ℂ) (v : Direction) :
    Prop :=
  ‖z‖ < W.radius ∧ (z.im = 0 → x ∈ M) ∧
    (z.im ≠ 0 → x = D.place T W.edge (frame b W.center z, v))

variable {W}

theorem Represents.above (h : W.Represents D T M x z v) (hz : 0 < z.im) :
    x = D.first (T.inside (frame b W.center z), v) :=
  (h.2.2 hz.ne').trans (D.place_left T W.edge (z := z) ⟨h.1, hz⟩ v)

theorem Represents.below (h : W.Represents D T M x z v) (hz : z.im < 0) :
    x = D.second (T.inside (frame b W.center (conj z)), reflect b v) := by
  have hc : conj z ∈ halfDisk W.radius :=
    ⟨by simpa using h.1, by rw [Complex.conj_im]; exact neg_pos.mpr hz⟩
  have he : W.edge.right (conj z) = frame b W.center z := by
    change reflectPoint b W.center (velocity (b : Direction) * conj z + W.center) = _
    rw [reflectPoint_frame, starRingEnd_self_apply]
    rfl
  rw [h.2.2 hz.ne, ← he]
  exact D.place_right T W.edge hc v

theorem Represents.seam_iff (h : W.Represents D T M x z v)
    (hl : ∀ p, D.first p ∉ M) (hr : ∀ p, D.second p ∉ M) :
    x ∈ M ↔ z.im = 0 := by
  refine ⟨fun hx => ?_, h.2.1⟩
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · rw [h.below hn] at hx
    exact (hr _ hx).elim
  · exact he
  · rw [h.above hp] at hx
    exact (hl _ hx).elim

theorem Represents.base (h : W.Represents D T M x z v) (hx : x ∉ M) :
    (D.fold x).1.val = frame b W.center (upper z) := by
  have hn : z.im ≠ 0 := fun he => hx (h.2.1 he)
  have hf : frame b W.center (upper z) ∈ interior Ω := by
    apply (W.half _ ?_).mpr
    · exact abs_pos.mpr hn
    · rcases hn.lt_or_gt with hl | hr
      · rw [upper_of_nonpos hl.le, Complex.norm_conj]
        exact h.1
      · rw [upper_of_nonneg hr.le]
        exact h.1
  suffices (D.fold x).1 = T.inside (frame b W.center (upper z)) by
    rw [this]
    simp [Table.inside, hf]
  rcases hn.lt_or_gt with hl | hr
  · rw [h.below hl, D.fold_second, upper_of_nonpos hl.le]
  · rw [h.above hr, D.fold_first, upper_of_nonneg hr.le]

variable {U : Set ℝ} {γ : ℝ → X} {s : ℝ}

/-- Representation throughout a developed segment. -/
def Segment (W : Disk Ω b) (D : Sheets Ω X) (T : Table Ω) (M : Set X)
    (γ : ℝ → X) (U : Set ℝ) (z : ℂ) (v : Direction) : Prop :=
  ∀ t ∈ U, W.Represents D T M (γ t) (line b z v t) v

namespace Segment

variable (L : W.Segment D T M γ U z v)

include L

theorem angle_above (ht : s ∈ U) (hs : 0 < (line b z v s).im) :
    (D.fold (γ s)).2 = v := by
  rw [(L s ht).above hs, D.fold_first]

theorem angle_below (ht : s ∈ U) (hs : (line b z v s).im < 0) :
    (D.fold (γ s)).2 = reflect b v := by
  rw [(L s ht).below hs, D.fold_second]

theorem radius (V : Set ℂ) {t u : ℝ}
    (ht : t ∈ U) (ht' : γ t ∉ M) (hu : u ∈ U) (hu' : γ u ∉ M) :
    |Metric.infDist (D.fold (γ t)).1.val V - Metric.infDist (D.fold (γ u)).1.val V| ≤
      |t - u| := by
  rw [(L t ht).base ht', (L u hu).base hu']
  exact radius_lipschitz _ _ _ _ _ _ _

variable (hl : ∀ p, D.first p ∉ M) (hr : ∀ p, D.second p ∉ M)

include hl hr

theorem hit (hs : s ∈ U) : γ s ∈ M ↔ (localVelocity b v).im * s + z.im = 0 := by
  rw [(L s hs).seam_iff hl hr, height]

/-- A seam contact has exactly two possibilities. Vanishing normal speed
keeps the whole line in the seam. Otherwise the hit is unique, and the
velocities on opposite sides satisfy specular reflection in either order. -/
theorem dichotomy (hs : s ∈ U) (hx : γ s ∈ M) :
    (inner ℝ (velocity v) (normal b) = 0 ∧ ∀ t ∈ U, γ t ∈ M) ∨
    (inner ℝ (velocity v) (normal b) ≠ 0 ∧
      (∀ t ∈ U, γ t ∈ M ↔ t = s) ∧
      ∀ p ∈ U, p < s → ∀ q ∈ U, s < q →
        (D.fold (γ q)).2 = reflect b (D.fold (γ p)).2) := by
  rw [← normal_speed]
  have h₀ := (L.hit hl hr hs).mp hx
  have he (t : ℝ) : (line b z v t).im = (localVelocity b v).im * (t - s) := by
    rw [height, mul_sub]
    linarith only [h₀]
  by_cases hm : (localVelocity b v).im = 0
  · refine .inl ⟨hm, fun t ht => ?_⟩
    rw [(L t ht).seam_iff hl hr, he, hm, zero_mul]
  refine .inr ⟨hm, ?_, ?_⟩
  · intro t ht
    rw [(L t ht).seam_iff hl hr, he, mul_eq_zero, or_iff_right hm, sub_eq_zero]
  · intro p hp hps q hq hsq
    rcases lt_or_gt_of_ne hm with hn | hn
    · have h₁ := L.angle_above hp (by rw [he]; exact mul_pos_of_neg_of_neg hn (sub_neg.mpr hps))
      have h₂ := L.angle_below hq (by rw [he]; exact mul_neg_of_neg_of_pos hn (sub_pos.mpr hsq))
      rw [h₁, h₂]
    · have h₁ := L.angle_below hp (by rw [he]; exact mul_neg_of_pos_of_neg hn (sub_neg.mpr hps))
      have h₂ := L.angle_above hq (by rw [he]; exact mul_pos hn (sub_pos.mpr hsq))
      rw [h₁, h₂]
      exact (sub_sub_cancel _ _).symm

/-- The exact affine and angular identities required by the collision
itinerary argument are consequences of the developed line. -/
theorem unfolding :
    (∀ t ∈ U, γ t ∈ M ↔ (localVelocity b v).im * t + z.im = 0) ∧
    (∀ t ∈ U, (localVelocity b v).im * t + z.im < 0 → (D.fold (γ t)).2 = reflect b v) ∧
    (∀ t ∈ U, 0 < (localVelocity b v).im * t + z.im → (D.fold (γ t)).2 = v) :=
  ⟨fun _ ht => L.hit hl hr ht,
    fun _ ht hn => L.angle_below ht (by rwa [height]),
    fun _ ht hp => L.angle_above ht (by rwa [height])⟩

end Segment
end Disk

/-- A local orbit is either a straight physical flight on an open sheet
or a straight line in a developed edge disk. The center of the latter
may depend on the orbit and time. -/
def StraightAt (D : Sheets Ω X) (T : Table Ω) (M : Set X)
    (a : Fin (n + 1) → ℝ) (γ : ℝ → X) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
    ((∃ (y : ℂ) (θ : Direction) (sheet : Phase Ω → X),
      (sheet = D.first ∨ sheet = D.second) ∧
      ∀ t ∈ U, y + t • velocity θ ∈ interior Ω ∧
        γ t = sheet (T.inside (y + t • velocity θ), θ)) ∨
    ∃ (i : Fin (n + 1)) (W : Disk Ω (a i)) (z : ℂ) (v : Direction),
      W.Segment D T M γ U z v)

end Seam

namespace Sheets

open Regular

variable (D : Sheets Ω X) (T : Table Ω)
    {ψ : ℝ → X → X} {r : X → ℝ} {F : LocalFlow D.measure ψ r}

/-- The unfolding law on a partial flow follows from its straight local
trajectories. Only the geometry on complete orbits is used. -/
theorem unfolding (hl : ∀ p, D.first p ∉ M) (hr : ∀ p, D.second p ∉ M)
    (hs : ∀ x ∈ F.complete, Seam.StraightAt D T M a (fun t => ψ t x)) :
    Itineraries.Unfolding F M (Prod.snd ∘ D.fold) (fun u i => reflect (a i) u) := by
  intro x hx
  obtain ⟨U, hu, h₀, h | h⟩ := hs x hx
  · obtain ⟨y, θ, e, he, hf⟩ := h
    dsimp only at hf
    have hoff (p) : e p ∉ M := by
      rcases he with rfl | rfl
      · exact hl p
      · exact hr p
    have hfold (p) : D.fold (e p) = p := by
      rcases he with rfl | rfl
      · exact D.fold_first p
      · exact D.fold_second p
    refine ⟨U, hu, h₀, 0, 1, θ, θ, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [(hf t ht).2, zero_mul, zero_add]
      exact iff_of_false (hoff _) one_ne_zero
    · intro t _ hn
      norm_num at hn
    · intro t ht _
      change (D.fold (ψ t x)).2 = _
      rw [(hf t ht).2, hfold]
    · exact fun h => (one_ne_zero h).elim
  · obtain ⟨i, W, z, v, hs'⟩ := h
    obtain ⟨hm, hn, hp⟩ := hs'.unfolding hl hr
    refine ⟨U, hu, h₀, (Seam.localVelocity (a i) v).im, z.im, reflect (a i) v, v,
      hm, hn, hp, fun _ => ⟨i, ?_⟩⟩
    exact (sub_sub_cancel _ _).symm

variable {R : ℝ} (G : Disks Ω a R) {φ : ℝ → Phase Ω → Phase Ω}
    (h : ∀ t, ∀ᵐ x ∂D.measure, D.fold (ψ t x) = φ t (D.fold x))
    [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsFiniteMeasure D.measure]
    [D.measure.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 D.measure)]
    {test : ℕ → AngleL2} {C L : ℝ} {β : Fin n → ℝ}

/-- A polygon criterion using straight local trajectories in place of
the angular collision law. -/
theorem criterion_of_straight (hc : QuadraticTubes D.measure r C)
    (hL : 0 ≤ L) (ho : ∀ᵐ x ∂D.measure, x ∈ F.complete → Continuous fun t => ψ t x)
    (hcalc : ∀ ω, Calculus ((F.dynamics_of_complete hc ho).flow ω)
      (Cutoff.projection D.measure F.radius L) ω)
    (hm : ∀ t, Measurable (φ t)) (hM : MeasurableSet M)
    (hl : ∀ p, D.first p ∉ M) (hr : ∀ p, D.second p ∉ M)
    (hs : ∀ x ∈ F.complete, Seam.StraightAt D T M a (fun t => ψ t x))
    (hd : DenseRange test)
    (ht : (D.diskAtlas T G h).PacketTests (F.analysis hc hL ho hcalc 0) test)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) φ Prod.snd a β :=
  D.criterion T G h F hc hL ho hcalc hm hM hl hr
    (D.unfolding T hl hr hs) hd ht hturn

end Sheets
end Billiards.Polygon.Double
