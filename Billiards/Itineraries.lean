import Billiards.Regular
import Billiards.PolygonFlow
import Billiards.Polytope

/-!
# Collision itineraries

Starting with the free-flight law and the update across a single local
seam, we construct a chronologically ordered list recording every crossing
exactly once. The law does not prescribe a velocity on the seam. We use
regular trajectories to justify finite itineraries for both angular and
Cartesian velocities, in either time direction.
-/

noncomputable section
open MeasureTheory Filter Topology Set

namespace Billiards.Itineraries

variable {V ι : Type*} {B : Set ℝ} {v : ℝ → V} {R : V → ι → V} {a b : ℝ}

/-- The two neighbouring flights are related by the indicated update. We
impose no convention on the velocity at the collision itself. -/
def Jump (v : ℝ → V) (R : V → ι → V) (c : ℝ) (i : ι) : Prop :=
  ∃ U ∈ 𝓝 c, ∀ p ∈ U, p < c → ∀ q ∈ U, c < q → v q = R (v p) i

/-- On an interval missing the seam, local free flight gives constant velocity. -/
theorem free_flight (hf : ∀ t ∉ B, ∀ᶠ u in 𝓝 t, v u = v t)
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, t ∉ B) : v b = v a := by
  refine isPreconnected_Icc.induction₂ (fun x y => v y = v x)
    (fun x hx => (hf x (h x hx)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h₁ h₂ => h₂.trans h₁) (fun _ _ _ _ h₁ => h₁.symm)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- A list of time-label pairs, including each collision time exactly once in
strictly increasing order. The final velocity is the chronological product. -/
structure Itinerary (B : Set ℝ) (v : ℝ → V) (R : V → ι → V)
    (a b : ℝ) (w : List (ℝ × ι)) : Prop where
  ordered : (w.map Prod.fst).Pairwise (· < ·)
  times : ∀ t, t ∈ w.map Prod.fst ↔ t ∈ Icc a b ∩ B
  jumps : ∀ z ∈ w, Jump v R z.1 z.2
  result : v b = (w.map Prod.snd).foldl R (v a)

/-- Remove the first collision and restart just after it. Finiteness gives
room for both adjacent samples even without a uniform flight-length bound. -/
theorem itinerary {a : ℝ} (hf : ∀ t ∉ B, ∀ᶠ u in 𝓝 t, v u = v t)
    (hj : ∀ t ∈ B, ∃ i, Jump v R t i)
    (hab : a ≤ b) (ha : a ∉ B) (hb : b ∉ B) (hfin : (Icc a b ∩ B).Finite) :
    ∃ w, Itinerary B v R a b w := by
  by_cases hne : (Icc a b ∩ B).Nonempty
  · obtain ⟨c, hc, hmin⟩ := hfin.isCompact.exists_isLeast hne
    have hac : a < c := hc.1.1.lt_of_ne (fun e => ha (e.symm ▸ hc.2))
    have hcb : c < b := hc.1.2.lt_of_ne (fun e => hb (e ▸ hc.2))
    obtain ⟨i, hi⟩ := hj c hc.2
    obtain ⟨U, hu, hjump⟩ := hi
    have hd : ((Icc a b ∩ B) \ {c})ᶜ ∈ 𝓝 c :=
      hfin.sdiff.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hu (inter_mem hd (Ioo_mem_nhds hac hcb)))
    obtain ⟨p, hlp, hpc⟩ := exists_between hl
    obtain ⟨q, hcq, hqr⟩ := exists_between hr
    have hp := hsub (show p ∈ Ioo l r from ⟨hlp, hpc.trans hr⟩)
    have hq := hsub (show q ∈ Ioo l r from ⟨hl.trans hcq, hqr⟩)
    have hqB : q ∉ B := fun h => hq.2.1 ⟨⟨⟨hq.2.2.1.le, hq.2.2.2.le⟩, h⟩, hcq.ne'⟩
    have hpv : v p = v a := by
      refine free_flight hf hp.2.2.1.le ?_
      intro t ht h
      exact (not_lt_of_ge (hmin ⟨⟨ht.1, ht.2.trans hp.2.2.2.le⟩, h⟩)) (ht.2.trans_lt hpc)
    have hqv : v q = R (v a) i := by
      rw [hjump p hp.1 hpc q hq.1 hcq, hpv]
    have hlt : Icc q b ∩ B ⊂ Icc a b ∩ B := by
      refine ssubset_iff_exists.mpr ⟨fun x h => ⟨⟨hq.2.2.1.le.trans h.1.1, h.1.2⟩, h.2⟩, c, hc, ?_⟩
      exact fun h => hcq.not_ge h.1.1
    obtain ⟨w, hw⟩ := itinerary hf hj hq.2.2.2.le hqB hb (hfin.subset hlt.1)
    refine ⟨(c, i) :: w, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      exact ⟨fun t ht => hcq.trans_le ((hw.times t).mp ht).1.1, hw.ordered⟩
    · intro t
      rw [List.map_cons, List.mem_cons, hw.times]
      constructor
      · rintro (rfl | ht)
        · exact hc
        · exact hlt.1 ht
      · intro ht
        by_cases he : t = c
        · exact .inl he
        refine .inr ⟨⟨?_, ht.1.2⟩, ht.2⟩
        by_contra! htq
        exact (hsub ⟨hl.trans_le (hmin ht), htq.trans hqr⟩).2.1 ⟨ht, he⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨U, hu, hjump⟩
      · exact hw.jumps z h
    · rw [List.map_cons, List.foldl_cons, hw.result, hqv]
  · have hfree : ∀ t ∈ Icc a b, t ∉ B := fun t ht h => hne ⟨t, ht, h⟩
    refine ⟨[], by simp, ?_, ?_, free_flight hf hab hfree⟩
    · intro t
      exact iff_of_false (by simp) (fun h => hne ⟨t, h⟩)
    · simp
termination_by (Icc a b ∩ B).ncard
decreasing_by exact Set.ncard_lt_ncard hlt hfin

/-- Traversal in reverse order undoes a list of involutions. -/
theorem undo (hR : ∀ u i, R (R u i) i = u) (w : List ι) (u : V) :
    w.reverse.foldl R (w.foldl R u) = u := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hR]

/-- Either endpoint can be the initial time. -/
theorem word (hR : ∀ u i, R (R u i) i = u)
    (hf : ∀ t ∉ B, ∀ᶠ u in 𝓝 t, v u = v t) (hj : ∀ t ∈ B, ∃ i, Jump v R t i)
    (ha : a ∉ B) (hb : b ∉ B) (hfin : (uIcc a b ∩ B).Finite) :
    ∃ w : List ι, v b = w.foldl R (v a) := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hfin
    obtain ⟨w, hw⟩ := itinerary hf hj h ha hb hfin
    exact ⟨_, hw.result⟩
  · rw [uIcc_of_ge h] at hfin
    obtain ⟨w, hw⟩ := itinerary hf hj h hb ha hfin
    exact ⟨(w.map Prod.snd).reverse, by rw [hw.result, undo hR]⟩

open Regular

section Local

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : ℝ → X → X} {r : X → ℝ} {C : ℝ}
    {F : LocalFlow μ φ r} {A : Set X} {d : X → V}

/-- Local geometry and collision law at time zero. The affine equation
represents a signed normal coordinate in a chart meeting at most one seam.
For a chart missing the seam, use the constant equation 1 = 0. -/
structure LocalLaw (F : LocalFlow μ φ r) (A : Set X) (d : X → V) (R : V → ι → V) : Prop where
  chart : ∀ x ∈ F.complete, ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
    ∃ m c : ℝ, ∀ u ∈ U, φ u x ∈ A ↔ m * u + c = 0
  flight : ∀ x ∈ F.regular A, x ∉ A → ∀ᶠ u in 𝓝 (0 : ℝ), d (φ u x) = d x
  impact : ∀ x ∈ F.regular A, x ∈ A → ∃ i, Jump (fun u => d (φ u x)) R 0 i

namespace LocalLaw

variable (L : LocalLaw F A d R)

private theorem translate {x : X} (hx : x ∈ F.complete) (t u : ℝ) :
    φ (u - t) (φ t x) = φ u x := by
  have he := F.add (u - t) t (hx _) (hx _)
  rw [sub_add_cancel] at he
  exact he.symm

private theorem translate_time (t : ℝ) :
    Tendsto (fun u => u - t) (𝓝 t) (𝓝 0) := by
  simpa using (continuous_id.tendsto t).sub_const t

include L

/-- Only a chart at the current point is needed to control any compact segment. -/
theorem finite {x : X} (hx : x ∈ F.regular A) {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ {t | φ t x ∈ A}).Finite := by
  refine F.finite_crossings hx ?_ hK
  intro t
  obtain ⟨U, ho, hu, m, c, h⟩ := L.chart _ (F.complete_shift hx.1 t)
  refine ⟨(fun u => u - t) ⁻¹' U, ho.preimage (by fun_prop), by simpa using hu,
    m, c - m * t, ?_⟩
  intro u hu'
  have he := h (u - t) hu'
  rw [translate hx.1, show m * (u - t) + c = m * u + (c - m * t) by ring] at he
  exact he

theorem flight_at {x : X} (hx : x ∈ F.regular A) (t : ℝ) (ht : φ t x ∉ A) :
    ∀ᶠ u in 𝓝 t, d (φ u x) = d (φ t x) := by
  filter_upwards [(translate_time t).eventually (L.flight _ (F.regular_shift hx t) ht)] with u hu
  rwa [← translate hx.1 t u]

theorem impact_at {x : X} (hx : x ∈ F.regular A) (t : ℝ) (ht : φ t x ∈ A) :
    ∃ i, Jump (fun u => d (φ u x)) R t i := by
  obtain ⟨i, U, hU, h⟩ := L.impact _ (F.regular_shift hx t) ht
  refine ⟨i, (fun u => u - t) ⁻¹' U, (translate_time t) hU, ?_⟩
  intro p hp hpt q hq htq
  have he := h (p - t) hp (sub_neg.mpr hpt) (q - t) hq (sub_pos.mpr htq)
  simpa only [translate hx.1] using he

/-- The word construction is valid simultaneously for every interval with
off-seam endpoints along the given regular trajectory. -/
theorem ordered {x : X} (hx : x ∈ F.regular A) (hab : a ≤ b)
    (ha : φ a x ∉ A) (hb : φ b x ∉ A) :
    ∃ w, Itinerary {t | φ t x ∈ A} (fun t => d (φ t x)) R a b w :=
  itinerary (L.flight_at hx) (L.impact_at hx) hab ha hb (L.finite hx isCompact_Icc)

/-- For each fixed time the two endpoint exceptions are null, and no
measurable selection of words is needed. -/
theorem words (hc : QuadraticTubes μ r C) (hA : μ A = 0) (hR : ∀ u i, R (R u i) i = u)
    (t : ℝ) : ∀ᵐ x ∂μ, ∃ w : List ι, d (φ t x) = w.foldl R (d x) := by
  have hn : ∀ᵐ x ∂μ, x ∉ A := by simpa [ae_iff] using hA
  filter_upwards [F.regular_ae hc hA, hn, (F.preserve hc t).quasiMeasurePreserving.ae hn]
    with x hx hx' ht
  have h₀ : φ 0 x ∉ A := by rwa [F.zero]
  have hw := word (a := 0) (b := t) (B := {s | φ s x ∈ A}) (v := fun s => d (φ s x))
    hR (L.flight_at hx) (L.impact_at hx) h₀ ht (L.finite hx isCompact_uIcc)
  simpa only [F.zero] using hw

end LocalLaw
/-- Local unfolding data. The signed distance to a candidate gluing plane
is affine in time. On each strict side the folded velocity is constant,
and at a seam the two values are related by the facet reflection. -/
def Unfolding (F : LocalFlow μ φ r) (A : Set X) (d : X → V) (R : V → ι → V) : Prop :=
  ∀ x ∈ F.complete, ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
    ∃ (m c : ℝ) (l e : V),
      (∀ u ∈ U, φ u x ∈ A ↔ m * u + c = 0) ∧
      (∀ u ∈ U, m * u + c < 0 → d (φ u x) = l) ∧
      (∀ u ∈ U, 0 < m * u + c → d (φ u x) = e) ∧
      (c = 0 → ∃ i, e = R l i)

/-- Tangencies are excluded on regular orbits. The sign of the normal
velocity decides the order of the two sides. -/
theorem Unfolding.localLaw (D : Unfolding F A d R) (hR : ∀ u i, R (R u i) i = u) :
    LocalLaw F A d R where
  chart x hx := by
    obtain ⟨U, ho, hu, m, c, l, e, h, _⟩ := D x hx
    exact ⟨U, ho, hu, m, c, h⟩
  flight x hx hA := by
    obtain ⟨U, ho, hu, m, c, l, e, h, hl, he, _⟩ := D x hx.1
    have hn : m * 0 + c ≠ 0 := fun hc => hA (by simpa [F.zero] using (h 0 hu).mpr hc)
    have hcont : Continuous (fun t : ℝ => m * t + c) := by fun_prop
    rcases hn.lt_or_gt with hc | hc
    · have hx' := hl 0 hu hc
      rw [F.zero] at hx'
      filter_upwards [ho.mem_nhds hu, (hcont.tendsto 0) (Iio_mem_nhds hc)] with u hU hu'
      exact (hl u hU hu').trans hx'.symm
    · have hx' := he 0 hu hc
      rw [F.zero] at hx'
      filter_upwards [ho.mem_nhds hu, (hcont.tendsto 0) (Ioi_mem_nhds hc)] with u hU hu'
      exact (he u hU hu').trans hx'.symm
  impact x hx hA := by
    obtain ⟨U, ho, hu, m, c, l, e, h, hl, he, hr⟩ := D x hx.1
    have hhit : φ 0 x ∈ A := by rwa [F.zero]
    have hm := F.transverse hx ho h hu hhit
    have hc : c = 0 := by simpa using (h 0 hu).mp hhit
    obtain ⟨i, hi⟩ := hr hc
    refine ⟨i, U, ho.mem_nhds hu, ?_⟩
    intro p hp hpt q hq htq
    change d (φ q x) = R (d (φ p x)) i
    rcases hm.lt_or_gt with hm | hm
    · rw [hl q hq (by rw [hc, add_zero]; exact mul_neg_of_neg_of_pos hm htq),
        he p hp (by rw [hc, add_zero]; exact mul_pos_of_neg_of_neg hm hpt), hi, hR]
    · rw [he q hq (by rw [hc, add_zero]; exact mul_pos hm htq),
        hl p hp (by rw [hc, add_zero]; exact mul_neg_of_pos_of_neg hm hpt), hi]

/-- Descend through a measurable factor. Countability makes the event
that some finite collision word works measurable. -/
theorem words_of_factor {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [MeasurableSpace V] [MeasurableEq V] [Countable ι]
    {ψ : ℝ → S → S} {p : X → S} {f : S → V}
    (hp : MeasurePreserving p μ ν) (hint : ∀ t, ∀ᵐ x ∂μ, p (φ t x) = ψ t (p x))
    (hf : Measurable f) (hψ : ∀ t, Measurable (ψ t))
    (hm : ∀ i, Measurable (fun u => R u i))
    (hw : ∀ t, ∀ᵐ x ∂μ, ∃ w : List ι, f (p (φ t x)) = w.foldl R (f (p x))) (t : ℝ) :
    ∀ᵐ s ∂ν, ∃ w : List ι, f (ψ t s) = w.foldl R (f s) := by
  have hfold (w : List ι) : Measurable (fun u => w.foldl R u) := by
    induction w with
    | nil => exact measurable_id
    | cons i w ih => exact ih.comp (hm i)
  have he : MeasurableSet {s | ∃ w : List ι, f (ψ t s) = w.foldl R (f s)} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun w =>
      measurableSet_eq_fun (hf.comp (hψ t)) ((hfold w).comp hf)
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable he).mpr
  filter_upwards [hw t, hint t] with x hx hi
  rwa [← hi]

end Local

section Polygon

open Polygon

variable {n : ℕ} {a : Fin (n + 1) → ℝ}
    {X S Y : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure S} {η : Measure Y}
    {φ : ℝ → X → X} {ψ : ℝ → S → S} {r : X → ℝ} {C : ℝ}
    {F : LocalFlow μ φ r} {A : Set X}

theorem polygon_words {d : X → Direction} (hc : QuadraticTubes μ r C) (hA : μ A = 0)
    (D : Unfolding F A d (fun u i => reflect (a i) u)) :
    FiniteWords μ φ d a := by
  have hR : ∀ u i, reflect (a i) (reflect (a i) u) = u := fun _ _ => sub_sub_cancel _ _
  have hfold (w : List (Fin (n + 1))) (u : Direction) :
      follow a w u = w.foldl (fun y i => reflect (a i) y) u := by
    induction w generalizing u with
    | nil => rfl
    | cons i w ih => exact ih _
  intro t
  filter_upwards [(D.localLaw hR).words hc hA hR t] with x hx
  obtain ⟨w, hw⟩ := hx
  exact ⟨w, hw.trans (hfold w _).symm⟩

/-- Use the first-sheet section to pass from the double to the table. -/
theorem polygon_table_words {p : Folding μ ν φ ψ} {v : S → Direction}
    (H : Charts p η v a) (hc : QuadraticTubes μ r C) (hA : μ A = 0)
    (D : Unfolding F A (v ∘ p.fold) (fun u i => reflect (a i) u)) :
    FiniteWords ν ψ v a := by
  intro t
  filter_upwards [H.first_qmp.ae (polygon_words hc hA D t),
    H.first_qmp.ae (p.intertwine t), H.section_ae] with s hs ht he
  simpa only [Function.comp_apply, ht, he] using hs

end Polygon

section Polytope

open Reflection Polytope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ι → E} {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S}
    {φ : ℝ → X → X} {ψ : ℝ → S → S} {r : X → ℝ} {C : ℝ}
    {F : LocalFlow μ φ r} {A : Set X}

/-- The Cartesian conclusion keeps the list of facet labels, as needed
for the product phase-space criterion. -/
theorem polytope_collisions {d : X → E} (hc : QuadraticTubes μ r C) (hA : μ A = 0)
    (D : Unfolding F A d (fun u i => mirror (n i) u)) (t : ℝ) :
    ∀ᵐ x ∂μ, ∃ w : List ι, d (φ t x) = bounce n (d x) w := by
  have hR : ∀ u i, mirror (n i) (mirror (n i) u) = u :=
    fun _ _ => Submodule.reflection_reflection _ _
  exact (D.localLaw hR).words hc hA hR t

theorem polytope_words {v : X → Metric.sphere (0 : E) 1}
    (hc : QuadraticTubes μ r C) (hA : μ A = 0)
    (D : Unfolding F A (fun x => (v x).val) (fun u i => mirror (n i) u)) :
    VelocityWords n μ φ v :=
  words_of_finite_collisions (polytope_collisions hc hA D)

/-- The gluing seams can live on a different space from the physical
velocity projection. Descend the finite lists through the folding map. -/
theorem polytope_table_collisions [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Countable ι]
    {p : X → S} {v : S → Metric.sphere (0 : E) 1}
    (hp : MeasurePreserving p μ ν) (hint : ∀ t, ∀ᵐ x ∂μ, p (φ t x) = ψ t (p x))
    (hv : Measurable v) (hψ : ∀ t, Measurable (ψ t))
    (hc : QuadraticTubes μ r C) (hA : μ A = 0)
    (D : Unfolding F A (fun x => (v (p x)).val) (fun u i => mirror (n i) u)) (t : ℝ) :
    ∀ᵐ s ∂ν, ∃ w : List ι, (v (ψ t s)).val = bounce n (v s).val w :=
  words_of_factor (R := fun u i => mirror (n i) u) hp hint (measurable_subtype_coe.comp hv)
    hψ (fun i => (mirror (n i)).continuous.measurable) (polytope_collisions hc hA D) t

end Polytope

end Billiards.Itineraries
