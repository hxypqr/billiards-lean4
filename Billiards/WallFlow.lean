import Billiards.WallMeasure
import Billiards.FrameFold
import Billiards.FrameSymmetry
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# From the frame double to the physical polytope

The static data specify how to develop the double near regular points.
The projection forgets the transverse column and the choice of sheet.
The same developed charts give its physical velocity, rotation action and
maximal flow. No measured lift or time map is supplied as an input.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace Billiards.Polytope.Wall
open Regular Development

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    {W : Wall Ω n} {f : Frame E} {a : ℝ≥0∞} {h : (interior Ω).Nonempty}

abbrev System (κ : Type*) (W : Wall Ω n) (c : ι → ℝ) (f : Frame E) (a : ℝ≥0∞) :=
  FlatAtlas κ (W.measure f) (a • (volume : Measure E).prod (Frame.stiefel f))
    Frame.v (W.radius c)

/-- Every interior frame on the first sheet has its usual coordinates
in a single chart. Admissible short-flight patches need not use that
chart near a face. -/
structure Model (A : System κ W c f a) (h : (interior Ω).Nonempty) : Prop where
  fibers : A.FrameFibers
  full : A.Full
  paired : A.Paired W.deck
  base : ∀ i x y, x ∈ (A.chart i).e.source → y ∈ (A.chart i).e.source →
    ((A.chart i).e x).1 = ((A.chart i).e y).1 → W.position x = W.position y
  first : ∃ i, ∀ p, W.first p ∈ (A.chart i).e.source ∧
    (A.chart i).e (W.first p) = (p.1.val, p.2)
  fold : Facet.FrameFold A Ω n W.position (fun x => (W.read h f x).2.val)

namespace Model

variable {A : System κ W c f a} (G : Model A h)
include G

omit [Nonempty ι] in
theorem position_eq {x y : W.State} (u : A.sameFrame x y) : W.position x = W.position y := by
  obtain ⟨i, hi, hj, he, _⟩ := u
  exact G.base i x y hi hj he

theorem read_eq {x y : W.State} (u : A.sameFrame x y) :
    W.read h f x = W.read h f y := by
  have he := G.position_eq u
  by_cases hx : W.position x ∈ interior Ω
  · have hy : W.position y ∈ interior Ω := he ▸ hx
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [W.position_read h f (not_not.mpr hx), W.position_read h f (not_not.mpr hy), he]
    · have hg : (fun t => W.position (A.launch.step t x)) =ᶠ[𝓝 (0 : ℝ)]
          (fun t => W.position (A.launch.step t y)) := by
        have hu : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < A.launch.scale * W.radius c x :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds
            (by simp [mul_pos A.launch.pos (A.launch.radius x)])
        exact hu.mono fun t ht => G.position_eq (G.fibers.step u t ht)
      exact (G.fold.derivative x hx).unique ((G.fold.derivative y hy).congr_of_eventuallyEq hg)
  · have hy : W.position y ∉ interior Ω := he ▸ hx
    rw [W.read_seam h f hx, W.read_seam h f hy]

omit [Nonempty ι] in
theorem first_eq {p q : ↥(interior Ω) × Frame E} (u : Frame.project p = Frame.project q) :
    A.sameFrame (W.first p) (W.first q) := by
  obtain ⟨i, hi⟩ := G.first
  refine ⟨i, (hi p).1, (hi q).1, ?_, ?_⟩
  · rw [(hi p).2, (hi q).2]
    exact congrArg (fun z : Z Ω => z.1.val) u
  · rw [(hi p).2, (hi q).2]
    exact congrArg (fun z : Z Ω => z.2.val) u

omit [Nonempty ι] in
theorem compatible : Launch.Compatible A.launch (Launch.withDeck A.sameFrame W.deck) :=
  (G.paired.deck W.deck_involutive (fun _ => rfl)).compatible G.fibers.compatible

def lift : Launch.Lift A.launch (W.measure f) (phaseProbability Ω) :=
  W.lift h f G.compatible
    (fun {x y} u => u.elim G.read_eq (fun e => (W.read_deck h f x).symm.trans (G.read_eq e)))
    (fun _ _ e => Or.inl (G.first_eq e))
    (fun p q e => Or.inr (by rw [W.deck_second]; exact G.first_eq e))

/-- Both open sheets, and all choices of transverse column above a
velocity, project to precisely the same continued time maps. -/
theorem project_flow (t : ℝ) (p : ↥(interior Ω) × Frame E) :
    W.read h f (A.launch.flow t (W.first p)) = G.lift.physical t (Frame.project p) ∧
    W.read h f (A.launch.flow t (W.second p)) = G.lift.physical t (Frame.project p) := by
  have u := G.first_eq (Frame.project_completePhase f (Frame.project p)).symm
  exact ⟨G.lift.agree (G.compatible.continued (Or.inl u) t),
    G.lift.agree (G.compatible.continued (Or.inr (by rw [W.deck_second]; exact u)) t)⟩

open Classical in
/-- Use the open interior chart after changing sheet, without forgetting
the transverse column. On the null seam any measurable continuation works. -/
def frameRead (x : W.State) : ↥(interior Ω) × Frame E :=
  ((W.read h f x).1, ((A.chart (Classical.choose G.first)).e
    (if 0 < x.val.2.2.1 then x else W.deck x)).2)

omit [Nonempty ι] in
theorem frameRead_measurable : Measurable G.frameRead := by
  have hm : MeasurableSet {x : W.State | 0 < x.val.2.2.1} :=
    measurableSet_lt measurable_const measurable_subtype_coe.snd.snd.fst
  exact (W.read_measurable h f).fst.prodMk
    (((A.chart (Classical.choose G.first)).law.measurable.comp
      (Measurable.ite hm measurable_id W.deck_measurable)).snd)

theorem frameRead_first (p : ↥(interior Ω) × Frame E) : G.frameRead (W.first p) = p := by
  have hp : 0 < (W.first p).val.2.2.1 := W.height_pos p.1.property
  rw [frameRead, W.read_first, if_pos hp, (Classical.choose_spec G.first p).2]
  rfl

theorem frameRead_second (p : ↥(interior Ω) × Frame E) : G.frameRead (W.second p) = p := by
  have hp : ¬ 0 < (W.second p).val.2.2.1 := not_lt.mpr (neg_nonpos.mpr
    (W.height_pos p.1.property).le)
  rw [frameRead, W.read_second, if_neg hp, W.deck_second, (Classical.choose_spec G.first p).2]
  rfl

theorem frameRead_preserve :
    MeasurePreserving G.frameRead (W.measure f) (Frame.frameProbability Ω f) := by
  have hm := G.frameRead_measurable
  refine ⟨hm, ?_⟩
  have hl : G.frameRead ∘ W.first = id := funext G.frameRead_first
  have hr : G.frameRead ∘ W.second = id := funext G.frameRead_second
  rw [measure, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_map hm W.first_measurable,
    Measure.map_map hm W.second_measurable, hl, hr, Measure.map_id, smul_add,
    ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

theorem read_factor : G.lift.folding.fold =ᵐ[W.measure f] Frame.project ∘ G.frameRead := by
  have hn : ∀ᵐ x ∂W.measure f, x ∉ W.seam := by simpa [ae_iff] using W.seam_null f
  filter_upwards [hn] with x hx
  change W.read h f x = Frame.project (G.frameRead x)
  obtain ⟨p, rfl | rfl⟩ := W.off_cases hx
  · rw [G.frameRead_first, W.read_first]
  · rw [G.frameRead_second, W.read_second]

variable [Countable κ]

def action (hb : Bornology.IsBounded Ω) :
    Fourier.Action (2 * Real.pi) (Lp ℂ 2 (W.measure f)) := by
  letI := W.probability h f hb
  exact (A.angular G.fibers G.full).action

end Model
end Billiards.Polytope.Wall
