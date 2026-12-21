import Billiards.Development
import Billiards.AngularKernel

/-!
# Gluing angular actions over a measured atlas

Each rotation stays in its chart and the formulas agree on overlaps. Choosing
one chart at each point then defines a global group action. Applying the
countable branch theorem to the inverse rotation proves measurability and
measure preservation together, without a measurability condition on that
choice. Only continuity along orbits is needed for the L² representation.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set Function

namespace Billiards.Development

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] {T : ℝ}

/-- Local circle rotations on a common model space, with invariant chart
targets. The inverse need only be continuous on the given target. -/
structure AtlasAction (ι : Type*) (μ : Measure X) (ρ : Measure Y)
    (ψ : AddCircle T → Y → Y) where
  chart : ι → Chart μ ρ
  cover : ∀ x, ∃ i, x ∈ (chart i).e.source
  inverse : ∀ i, ContinuousOn (chart i).e.symm (chart i).e.target
  zero : ∀ y, ψ 0 y = y
  add : ∀ s t y, ψ (s + t) y = ψ s (ψ t y)
  preserve : ∀ t, MeasurePreserving (ψ t) ρ ρ
  continuous : ∀ y, Continuous (fun t => ψ t y)
  stay : ∀ i t, MapsTo (ψ t) (chart i).e.target (chart i).e.target
  agree : ∀ i j x, x ∈ (chart i).e.source → x ∈ (chart j).e.source → ∀ t,
    (chart i).e.symm (ψ t ((chart i).e x)) =
      (chart j).e.symm (ψ t ((chart j).e x))

namespace AtlasAction

variable {μ : Measure X} {ρ : Measure Y} {ψ : AddCircle T → Y → Y}
    (A : AtlasAction ι μ ρ ψ)

private def index (x : X) := Classical.choose (A.cover x)

/-- The global point action is defined entirely by the atlas. -/
def rotate (t : AddCircle T) (x : X) : X :=
  (A.chart (A.index x)).e.symm (ψ t ((A.chart (A.index x)).e x))

theorem rotate_eq (i : ι) {x : X} (hx : x ∈ (A.chart i).e.source) (t : AddCircle T) :
    A.rotate t x = (A.chart i).e.symm (ψ t ((A.chart i).e x)) :=
  A.agree (A.index x) i x (Classical.choose_spec (A.cover x)) hx t

theorem rotate_mem (i : ι) (t : AddCircle T) :
    MapsTo (A.rotate t) (A.chart i).e.source (A.chart i).e.source := by
  intro x hx
  rw [A.rotate_eq i hx]
  exact (A.chart i).e.map_target (A.stay i t ((A.chart i).e.map_source hx))

theorem coordinates (i : ι) {x : X} (hx : x ∈ (A.chart i).e.source) (t : AddCircle T) :
    (A.chart i).e (A.rotate t x) = ψ t ((A.chart i).e x) := by
  rw [A.rotate_eq i hx]
  exact (A.chart i).e.right_inv (A.stay i t ((A.chart i).e.map_source hx))

@[simp] theorem rotate_zero (x : X) : A.rotate 0 x = x := by
  obtain ⟨i, hi⟩ := A.cover x
  rw [A.rotate_eq i hi, A.zero, (A.chart i).e.left_inv hi]

theorem rotate_add (s t : AddCircle T) (x : X) :
    A.rotate (s + t) x = A.rotate s (A.rotate t x) := by
  obtain ⟨i, hi⟩ := A.cover x
  rw [A.rotate_eq i hi, A.rotate_eq i (A.rotate_mem i t hi), A.coordinates i hi, A.add]

theorem continuous_orbit (x : X) : Continuous (fun t => A.rotate t x) := by
  obtain ⟨i, hi⟩ := A.cover x
  simp_rw [A.rotate_eq i hi]
  exact (A.inverse i).comp_continuous (A.continuous _) fun t =>
    A.stay i t ((A.chart i).e.map_source hi)

/-- The local angular maps are measurable equivalences by the angle group law. -/
def model (t : AddCircle T) : Y ≃ᵐ Y where
  toFun := ψ t
  invFun := ψ (-t)
  left_inv y := by rw [← A.add, neg_add_cancel, A.zero]
  right_inv y := by rw [← A.add, add_neg_cancel, A.zero]
  measurable_toFun := (A.preserve t).measurable
  measurable_invFun := (A.preserve (-t)).measurable

def branch (t : AddCircle T) (i : ι) : Branch μ ρ (A.rotate t) where
  initial := A.chart i
  final := A.chart i
  domain := (A.chart i).e.source
  measurable := (A.chart i).source
  start := Subset.rfl
  finish := A.rotate_mem i t
  T := A.model t
  preserving := A.preserve t
  develop _ hx := A.coordinates i hx t

theorem left_inverse (t : AddCircle T) : LeftInverse (A.rotate (-t)) (A.rotate t) :=
  fun x => by rw [← A.rotate_add, neg_add_cancel, A.rotate_zero]

theorem preimage (t : AddCircle T) (s : Set X) :
    A.rotate t ⁻¹' s = A.rotate (-t) '' s := by
  ext x
  constructor
  · intro hx
    exact ⟨A.rotate t x, hx, A.left_inverse t x⟩
  · rintro ⟨y, hy, rfl⟩
    change A.rotate t (A.rotate (-t) y) ∈ s
    rwa [← A.rotate_add, add_neg_cancel, A.rotate_zero]

/-- A radius given in each chart by an invariant local function is invariant
under global rotation. In a frame chart it can depend on position alone. -/
theorem invariant (r : X → ℝ)
    (h : ∀ i, ∃ d : Y → ℝ, (∀ x ∈ (A.chart i).e.source, r x = d ((A.chart i).e x)) ∧
      ∀ t y, d (ψ t y) = d y) (t : AddCircle T) (x : X) :
    r (A.rotate t x) = r x := by
  obtain ⟨i, hi⟩ := A.cover x
  obtain ⟨d, hd, hp⟩ := h i
  rw [hd _ (A.rotate_mem i t hi), A.coordinates i hi, hp, hd x hi]

variable [Countable ι]

theorem image (t : AddCircle T) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (A.rotate t '' s) ∧ μ (A.rotate t '' s) = μ s :=
  image_of_cover (A.left_inverse t).injective.injOn (A.branch t)
    (fun x _ => mem_iUnion.mpr (A.cover x)) (subset_univ _) hs

/-- Countably many measured branches suffice to get the exact global law. -/
theorem preserving (t : AddCircle T) : MeasurePreserving (A.rotate t) μ μ := by
  have hm : Measurable (A.rotate t) := by
    intro s hs
    rw [A.preimage]
    exact (A.image (-t) hs).1
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, A.preimage, (A.image (-t) hs).2]

variable [BorelSpace X] [NormalSpace X] [IsFiniteMeasure μ] [μ.WeaklyRegular]

/-- Lift the angle to real time for the orbit continuity theorem, then descend
the resulting continuous L² orbit along the quotient map. -/
theorem strong (u : Lp ℂ 2 μ) :
    Continuous (fun t => Lp.compMeasurePreserving (A.rotate t) (A.preserving t) u) := by
  have hq : IsQuotientMap ((↑) : ℝ → AddCircle T) := QuotientAddGroup.isQuotientMap_mk _
  apply hq.continuous_iff.mpr
  exact Koopman.strong_of_orbits (φ := fun t : ℝ => A.rotate (t : AddCircle T))
    (fun t => A.preserving _) (Eventually.of_forall fun x =>
      (A.continuous_orbit x).comp hq.continuous) u

/-- The circle representation on the total space, with no global action
or strong continuity assumption among the atlas data. -/
def action : Fourier.Action T (Lp ℂ 2 μ) :=
  Fourier.ofMeasurePreserving A.rotate A.preserving (Eventually.of_forall A.rotate_zero)
    (fun s t => Eventually.of_forall (A.rotate_add s t)) A.strong

theorem action_ae (t : AddCircle T) (u : Lp ℂ 2 μ) :
    ⇑(A.action.act t u) =ᵐ[μ] u ∘ A.rotate t :=
  Lp.coeFn_compMeasurePreserving u (A.preserving t)

/-- The global pullback has the prescribed coordinate formula on every chart,
including overlaps. -/
theorem action_chart_ae (i : ι) (t : AddCircle T) (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ.restrict (A.chart i).e.source,
      A.action.act t u x = u ((A.chart i).e.symm (ψ t ((A.chart i).e x))) := by
  filter_upwards [ae_restrict_of_ae (A.action_ae t u), ae_restrict_mem (A.chart i).source]
    with x hx hi
  rw [hx, Function.comp_apply, A.rotate_eq i hi]

theorem supported [Fact (0 < T)] {r : X → ℝ} (hr : Measurable r)
    (h : ∀ i, ∃ d : Y → ℝ, (∀ x ∈ (A.chart i).e.source, r x = d ((A.chart i).e x)) ∧
      ∀ t y, d (ψ t y) = d y) (L : ℝ) :
    ∀ ε, 0 < ε → ∀ j u, Cutoff.projection μ hr L ε u = 0 →
      Cutoff.projection μ hr L ε (A.action.proj j u) = 0 :=
  AngularKernel.supported A.action A.rotate A.preserving A.action_ae hr
    (fun t => Eventually.of_forall (A.invariant r h t)) L

end AtlasAction

section Frames

open scoped ENNReal Billiards.Frame

variable {P E : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure X} {σ : Measure P} [SFinite σ]
    {a : ℝ≥0∞} {f : Frame E}

/-- Gluing for charts with full Stiefel fibers and orthogonal transition maps.
The base transition is immaterial since each angular orbit fixes position.
A common scalar in the coordinate law allows normalized chart volume. -/
def frameAtlas (C : ι → Chart μ (a • σ.prod (Frame.stiefel f)))
    (cover : ∀ x, ∃ i, x ∈ (C i).e.source)
    (inverse : ∀ i, ContinuousOn (C i).e.symm (C i).e.target)
    (full : ∀ i z, z ∈ (C i).e.target → ∀ k : Frame E, (z.1, k) ∈ (C i).e.target)
    (change : ∀ i j x, x ∈ (C i).e.source → x ∈ (C j).e.source →
      ∃ L : E ≃ₗᵢ[ℝ] E,
        ((C j).e x).2 = Frame.map L.toLinearIsometry ((C i).e x).2 ∧
        ∀ k : Frame E, (C i).e.symm (((C i).e x).1, k) =
          (C j).e.symm (((C j).e x).1, Frame.map L.toLinearIsometry k)) :
    AtlasAction ι μ (a • σ.prod (Frame.stiefel f)) Frame.phase where
  chart := C
  cover := cover
  inverse := inverse
  zero := Frame.phase_zero
  add := Frame.phase_add
  preserve t := ((MeasurePreserving.id σ).prod (Frame.stiefel_rotate f t)).smul_measure a
  continuous z := Frame.continuous_phase.comp (continuous_id.prodMk continuous_const)
  stay i t z hz := full i z hz (Frame.rotate t z.2)
  agree i j x hi hj t := by
    obtain ⟨L, hL, hlift⟩ := change i j x hi hj
    unfold Frame.phase
    rw [hlift, Frame.map_rotate, hL]

end Frames

end Billiards.Development
