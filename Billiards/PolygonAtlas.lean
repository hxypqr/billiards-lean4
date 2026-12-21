import Billiards.PolygonSpace
import Billiards.FlatControl

/-!
# Static charts for the metric polygonal double

A rigid spatial coordinate formula, with the corresponding tangent angle,
determines a flight germ via the inverse chart. Across a seam, the deck
involution conjugates the developed position and reflects the direction.
This works also for velocities tangent to the seam.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ENNReal

namespace Billiards.Polygon.Double.Boundary
open Development Regular

variable {n : ℕ} {Ω : Set ℂ} {a : Fin (n + 1) → ℝ}
    {B : Boundary Ω a} {i : Fin (n + 1)} {V : Set ℂ} {T : Table Ω}
    {ι : Type*} {m : ℝ≥0∞}

namespace Patch

variable (P : B.Patch i)

/-- In the unfolded disk the deck map is conjugation in position
together with reflection of the tangent vector. -/
theorem deck_chart {z : ℂ} (hz : ‖z‖ < P.radius) (v : Direction) :
    B.deck (P.chart ⟨(z, v), hz⟩) =
      P.chart ⟨(conj z, reflect (a i) v), by simpa using hz⟩ := by
  apply Subtype.ext
  change swap (P.chart ⟨(z, v), hz⟩).val = _
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · simp [chart, hn.not_ge, hn.le]
  · have hc : conj z = z := by apply Complex.ext <;> simp [he]
    simp only [chart, hc, he, le_refl, if_true]
    exact (congrArg swap (B.glued (P.middle z hz he) v)).trans (swap_swap _)
  · simp [chart, hp.le, hp.not_ge, reflect]

theorem conj_line (b : ℝ) (z : ℂ) (v : Direction) (t : ℝ) :
    conj (Seam.line b z v t) = Seam.line b (conj z) (reflect b v) t := by
  have hv : Seam.localVelocity b (reflect b v) = conj (Seam.localVelocity b v) := by
    change conj (velocity (b : Direction)) * velocity (reflect b v) = _
    rw [← Seam.reflect_localVelocity, ← mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_velocity]
    simp
  rw [Seam.line, Seam.line, map_add, Complex.real_smul, map_mul, Complex.conj_ofReal,
    hv, Complex.real_smul]

end Patch

/-- A flat atlas with the same position and direction normalization in
all coordinate images. -/
abbrev PlanarAtlas (B : Boundary Ω a) (T : Table Ω) (ι : Type*) (m : ℝ≥0∞) (V : Set ℂ) :=
  FlatAtlas ι (B.sheets T).measure (m • (volume : Measure ℂ).prod angleProbability)
    velocity (B.radius V)

variable (A : B.PlanarAtlas T ι m V)

/-- A static change of coordinates on a spatial neighborhood for one
direction. The rigid motion can reverse orientation on the second sheet. -/
def Reads {U : Set ℂ} (place : U → B.State) (frame : ℂ → ℂ) (x : U) (v : Direction) :
    Prop :=
  ∃ (j : ι) (Q : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ) (w : Direction),
    velocity w = Q (velocity v) ∧
    ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, place ⟨y, hy⟩ ∈ (A.chart j).e.source ∧
      (A.chart j).e (place ⟨y, hy⟩) = (Q (frame y) + b, w)

variable {A}

theorem Reads.flight {U : Set ℂ} {place : U → B.State} {frame : ℂ → ℂ} {x : U}
    {v : Direction} (h : Reads A place frame x v) (ho : IsOpen U)
    {γ : ℝ → ℂ} (hc : Continuous γ) (hz : γ 0 = x.val)
    (he : ∀ t, frame (γ t) = frame x.val + t • velocity v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ ht : γ t ∈ U, A.launch.step t (place x) = place ⟨γ t, ht⟩ := by
  obtain ⟨j, Q, b, w, hw, hq⟩ := h
  have h₀ := hq.self_of_nhds x.property
  have ht : Tendsto γ (𝓝 0) (𝓝 x.val) := hz ▸ hc.tendsto 0
  filter_upwards [A.step_germ j (place x) h₀.1, ht.eventually hq,
    ht.eventually (ho.eventually_mem x.property)] with t hstep hp hu
  refine ⟨hu, ?_⟩
  change A.step t (place x) = _
  rw [← hstep, FlatAtlas.path, h₀.2]
  have hd : Development.flight A.velocity t (Q (frame x.val) + b, w) =
      (A.chart j).e (place ⟨γ t, hu⟩) := by
    rw [(hp hu).2, he t, map_add, map_smul]
    change (Q (frame x.val) + b + t • velocity w, w) = _
    rw [hw, add_right_comm]
  rw [hd, (A.chart j).e.left_inv (hp hu).1]

namespace Patch

variable (P : B.Patch i) {z : ℂ} {v : Direction}

/-- Use the Euclidean reference frame in the chart for edge i. -/
def Aligned (A : B.PlanarAtlas T ι m V) (hz : ‖z‖ < P.radius) (v : Direction) : Prop :=
  Reads (U := {w : ℂ | ‖w‖ < P.radius}) A
    (fun w => P.chart ⟨(w.val, v), w.property⟩)
    (Seam.frame (a i) P.center) ⟨z, hz⟩ v

variable {P} {hz : ‖z‖ < P.radius}

theorem Aligned.step (h : P.Aligned A hz v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ ht : ‖Seam.line (a i) z v t‖ < P.radius,
      A.launch.step t (P.chart ⟨(z, v), hz⟩) =
        P.chart ⟨(Seam.line (a i) z v t, v), ht⟩ := by
  unfold Aligned at h
  exact h.flight (isOpen_lt continuous_norm continuous_const)
    (γ := Seam.line (a i) z v) (by unfold Seam.line; fun_prop) (by simp [Seam.line])
    (Seam.frame_line _ _ _ _)

theorem Aligned.straight (h : P.Aligned A hz v) :
    Seam.StraightAt (B.sheets T) T B.seam a
      (fun t => A.launch.step t (P.chart ⟨(z, v), hz⟩)) := by
  obtain ⟨U, hu, ho, h₀⟩ := mem_nhds_iff.mp h.step
  have hp (t) (ht : t ∈ U) := hu ht
  exact P.straight T ho h₀ z v (fun t ht => (hp t ht).choose)
    (fun t ht => (hp t ht).choose_spec)

theorem Aligned.deck (h : P.Aligned A hz v)
    (hr : P.Aligned A (z := conj z) (by simpa using hz) (reflect (a i) v)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), B.deck (A.launch.step t (P.chart ⟨(z, v), hz⟩)) =
      A.launch.step t (B.deck (P.chart ⟨(z, v), hz⟩)) := by
  filter_upwards [h.step, hr.step] with t ht ht'
  obtain ⟨hu, he⟩ := ht
  obtain ⟨hu', he'⟩ := ht'
  rw [he, P.deck_chart, P.deck_chart, he']
  apply congrArg P.chart
  exact Subtype.ext (Prod.ext (conj_line _ _ _ _) rfl)

end Patch

/-- Agreement with the two sheet embeddings and with a disk about each
open edge point. Only spatial germs in the original coordinates are used. -/
structure Compatible (A : B.PlanarAtlas T ι m V) : Prop where
  sheet : ∀ p : Phase Ω, ∀ e : Phase Ω → B.State,
    e = (B.sheets T).first ∨ e = (B.sheets T).second →
      Reads A (fun x => e (x, p.2)) id p.1 p.2
  edge : ∀ i, ∀ w ∈ B.edge i, ∃ (P : B.Patch i) (z : ℂ) (hz : ‖z‖ < P.radius),
    z.im = 0 ∧ Seam.frame (a i) P.center z = w ∧ ∀ v, P.Aligned A hz v

namespace Compatible

variable (H : Compatible A)
include H

theorem sheet_step (p : Phase Ω) (e : Phase Ω → B.State)
    (he : e = (B.sheets T).first ∨ e = (B.sheets T).second) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p.1.val + t • velocity p.2 ∈ interior Ω ∧
      A.launch.step t (e p) = e (T.inside (p.1.val + t • velocity p.2), p.2) := by
  have h := (H.sheet p e he).flight isOpen_interior
    (γ := fun t : ℝ => p.1.val + t • velocity p.2) (by fun_prop) (by simp) (fun _ => rfl)
  filter_upwards [h] with t ht
  obtain ⟨hu, he'⟩ := ht
  exact ⟨hu, by simpa only [Table.inside, dif_pos hu] using he'⟩

theorem edge_chart {x : B.State} (hx : x ∈ B.seam) :
    ∃ (i : Fin (n + 1)) (P : B.Patch i) (z : ℂ) (hz : ‖z‖ < P.radius) (v : Direction),
      x = P.chart ⟨(z, v), hz⟩ ∧ P.Aligned A hz v ∧
      P.Aligned A (z := conj z) (by simpa using hz) (reflect (a i) v) := by
  obtain ⟨i, w, hw, v, rfl⟩ := (B.mem_seam_iff x).mp hx
  obtain ⟨P, z, hz, hm, he, h⟩ := H.edge i w hw
  refine ⟨i, P, z, hz, v, ?_, h v, ?_⟩
  · apply Subtype.ext
    simp [onEdge, Patch.chart, hm, he]
  · have hconj : conj z = z := by apply Complex.ext <;> simp [hm]
    simpa only [hconj] using h (reflect (a i) v)

omit H in
theorem off_seam {x : B.State} (hx : x ∉ B.seam) :
    ∃ p : Phase Ω, x = B.first p ∨ x = B.deck (B.first p) := by
  obtain ⟨z, _, v, he | he⟩ := x.property
  · have hz : B.position x = z := congrArg Prod.fst he
    have hm : z ∈ interior Ω := hz ▸ (show B.position x ∈ interior Ω from not_not.mp hx)
    exact ⟨(⟨z, hm⟩, v), Or.inl (Subtype.ext he)⟩
  · have hz : B.position x = z := congrArg Prod.fst he
    have hm : z ∈ interior Ω := hz ▸ (show B.position x ∈ interior Ω from not_not.mp hx)
    exact ⟨(⟨z, hm⟩, v), Or.inr (Subtype.ext he)⟩

/-- Both sides of a gluing have a straight local representation, including
the tangential case in which the trajectory remains on the diameter. -/
theorem straight (x : B.State) :
    Seam.StraightAt (B.sheets T) T B.seam a (fun t => A.launch.step t x) := by
  by_cases hx : x ∈ B.seam
  · obtain ⟨_, _, _, _, _, rfl, h, _⟩ := H.edge_chart hx
    exact h.straight
  have hs (p : Phase Ω) (e : Phase Ω → B.State)
      (he : e = (B.sheets T).first ∨ e = (B.sheets T).second) :
      Seam.StraightAt (B.sheets T) T B.seam a (fun t => A.launch.step t (e p)) := by
    obtain ⟨U, hu, ho, hz⟩ := mem_nhds_iff.mp (H.sheet_step p e he)
    exact ⟨U, ho, hz, Or.inl ⟨p.1.val, p.2, e, he, fun _ ht => hu ht⟩⟩
  obtain ⟨p, rfl | rfl⟩ := off_seam hx
  · exact hs p _ (Or.inl rfl)
  · exact hs p _ (Or.inr rfl)

/-- Deck symmetry at time zero is a consequence of the chart formulas.
The atlas is not required to assign paired patch indices. -/
theorem deck_step (x : B.State) :
    ∀ᶠ t in 𝓝 (0 : ℝ), B.deck (A.launch.step t x) = A.launch.step t (B.deck x) := by
  by_cases hx : x ∈ B.seam
  · obtain ⟨_, _, _, _, _, rfl, h, hr⟩ := H.edge_chart hx
    exact h.deck hr
  obtain ⟨p, hp⟩ := off_seam hx
  have h₁ := H.sheet_step p (B.sheets T).first (Or.inl rfl)
  have h₂ := H.sheet_step p (B.sheets T).second (Or.inr rfl)
  filter_upwards [h₁, h₂] with t ht hu
  have he : B.deck (A.launch.step t (B.first p)) =
      A.launch.step t (B.deck (B.first p)) := (congrArg B.deck ht.2).trans hu.2.symm
  rcases hp with rfl | rfl
  · exact he
  · rw [B.deck_involutive, ← he, B.deck_involutive]

/-- The same reflection symmetry holds on the entire continued flow. -/
theorem deck_flow (t : ℝ) (x : B.State) :
    B.deck (A.launch.flow t x) = A.launch.flow t (B.deck x) :=
  ((B.symmetry A.launch H.deck_step).flow t x).symm

theorem straight_flow (x : B.State) :
    Seam.StraightAt (B.sheets T) T B.seam a (fun t => A.launch.flow t x) :=
  (B.sheets T).straight T A.launch H.straight x

variable [Countable ι]

/-- The same flat atlas supplies the partial dynamics, its volume control,
and the local unfolding along every complete orbit. -/
theorem unfolding :
    Itineraries.Unfolding A.localFlow B.seam
      (Prod.snd ∘ (B.sheets T).fold) (fun u i => reflect (a i) u) :=
  (B.sheets T).unfolding T (B.first_off T) (B.second_off T)
    (fun x _ => H.straight_flow x)

theorem intertwine (t : ℝ) :
    ∀ᵐ x ∂(B.sheets T).measure, B.fold T (A.launch.flow t x) =
      (B.sheets T).billiard A.launch t (B.fold T x) :=
  (B.sheets T).intertwine A.launch (B.symmetry A.launch H.deck_step)
    (fun _ => rfl) (B.fold_deck T) A.control t

omit H in
theorem tubes (hf : V.Finite) (hne : V.Nonempty) :
    ∃ C, QuadraticTubes (B.sheets T).measure (B.radius V) C :=
  (B.sheets T).vertex_tubes T hf hne ((B.radius_ae T V).mono fun _ h => h.le)

omit H in
theorem double_dynamics (A : B.PlanarAtlas T ι m V) (hf : V.Finite) (hne : V.Nonempty) :
    Koopman.Dynamics (B.sheets T).measure A.launch.flow := by
  letI := (B.sheets T).probability_of_table T
  obtain ⟨_, hc⟩ := tubes (B := B) (T := T) hf hne
  exact A.dynamics hc

/-- The physical time maps preserve normalized volume and act strongly
continuously on L², independently of the smoothing construction. -/
theorem dynamics (hf : V.Finite) (hne : V.Nonempty) :
    Koopman.Dynamics (phaseProbability Ω) ((B.sheets T).billiard A.launch) :=
  ((B.sheets T).folding H.intertwine).dynamics (double_dynamics A hf hne)
    ((B.sheets T).measurable_billiard A.launch A.control)

/-- The physical velocity is updated by a finite list of reflections for
each fixed time, without a uniform bound on collision counts. -/
theorem words (hf : V.Finite) (hne : V.Nonempty) :
    FiniteWords (phaseProbability Ω) ((B.sheets T).billiard A.launch) Prod.snd a := by
  obtain ⟨_, hc⟩ := tubes (B := B) (T := T) hf hne
  have hw := Itineraries.polygon_words hc (B.seam_null T) H.unfolding
  intro t
  filter_upwards [(B.sheets T).first_qmp.ae (hw t)] with p hp
  simpa only [Function.comp_apply, Sheets.billiard, (B.sheets T).fold_first] using hp

variable {R κ τ : ℝ} [Fact (0 < τ)] {β : Fin n → ℝ}
    {U : Fourier.Action τ (Lp ℂ 2 (B.sheets T).measure)}

/-- The criterion for the glued metric space from an atlas with static
coordinate laws. The remaining analytic input concerns smoothing on
the double and its ordinary spatial derivatives on the core. -/
theorem criterion (G : Disks Ω a R) (hf : V.Finite) (hne : V.Nonempty) (hκ : 0 ≤ κ)
    (M : Smoothing ((double_dynamics A hf hne).flow 0) (Cutoff.projection (B.sheets T).measure
        (B.radius_continuous V).measurable κ) 0 U)
    (h₁ : (B.atlas T A.launch H.deck_step A.control G).sheet.OrientedCore M.core)
    (h₂ : ∀ i, ((B.atlas T A.launch H.deck_step A.control G).side i).OrientedCore M.core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) ((B.sheets T).billiard A.launch) Prod.snd a β :=
  B.criterion T A.launch H.deck_step A.control G hf hne hκ H.straight
    (fun _ => M) (fun _ => h₁) (fun _ => h₂) hturn

end Compatible

end Billiards.Polygon.Double.Boundary
