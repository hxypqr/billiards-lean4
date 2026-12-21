import Billiards.Continuation
import Billiards.Development

/-!
# Launching straight flights from a flat atlas

Each patch supplies one chart containing a short flight from its points.
Rigid changes of coordinates respect the selected velocity. This suffices
to identify the local flight germs, construct a launch, and prove that its
steps agree throughout the safe time interval in every admissible chart.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Billiards.Development

open Billiards.Regular

variable {X E V ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace V] [MeasurableSpace V]

/-- A family of phase charts with a short straight segment from each point
of a measurable patch. The chart domains may be larger than their patches.
The speed comparison for the radius only concerns a fixed velocity fiber. -/
structure FlatAtlas (ι : Type*) (μ : Measure X) (ρ : Measure (E × V))
    (v : V → E) (r : X → ℝ) where
  chart : ι → Chart μ ρ
  openSource : ∀ i, IsOpen (chart i).e.source
  openTarget : ∀ i, IsOpen (chart i).e.target
  continuousInv : ∀ i, ContinuousOn (chart i).e.symm (chart i).e.target
  velocity : Measurable v
  unit : ∀ w, ‖v w‖ = 1
  scale : ℝ
  pos : 0 < scale
  radius : ∀ x, 0 < r x
  measurable_radius : Measurable r
  patch : ι → Set X
  measurable_patch : ∀ i, MeasurableSet (patch i)
  cover : ∀ x, ∃ i, x ∈ patch i
  source : ∀ i, patch i ⊆ (chart i).e.source
  stay : ∀ i x, x ∈ patch i → ∀ t : ℝ, |t| < scale * r x →
    flight velocity t ((chart i).e x) ∈ (chart i).e.target
  lip : ∀ i x y, x ∈ (chart i).e.source → y ∈ (chart i).e.source →
    ((chart i).e x).2 = ((chart i).e y).2 →
    |r x - r y| ≤ ‖((chart i).e x).1 - ((chart i).e y).1‖
  change : ∀ i j x, x ∈ (chart i).e.source → x ∈ (chart j).e.source →
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (b : E) (R : V ≃ᵐ V), (∀ w, v (R w) = Q (v w)) ∧
      ∀ᶠ y in 𝓝 x, (chart j).e y =
        (Q ((chart i).e y).1 + b, R ((chart i).e y).2)

namespace FlatAtlas

variable {μ : Measure X} {ρ : Measure (E × V)} {v : V → E} {r : X → ℝ}
    (A : FlatAtlas ι μ ρ v r)

/-- Straight transport in one chart, evaluated only while its coordinates
belong to the chart target. -/
def path (i : ι) (x : X) (t : ℝ) : X :=
  (A.chart i).e.symm (flight A.velocity t ((A.chart i).e x))

theorem coordinates (i : ι) (x : X) (t : ℝ)
    (ht : flight A.velocity t ((A.chart i).e x) ∈ (A.chart i).e.target) :
    (A.chart i).e (A.path i x t) = flight A.velocity t ((A.chart i).e x) :=
  (A.chart i).e.right_inv ht

theorem flight_zero (z : E × V) : flight A.velocity 0 z = z := by
  change (z.1 + (0 : ℝ) • v z.2, z.2) = z
  simp

theorem flight_add (z : E × V) (s t : ℝ) :
    flight A.velocity s (flight A.velocity t z) = flight A.velocity (s + t) z := by
  change (z.1 + t • v z.2 + s • v z.2, z.2) = (z.1 + (s + t) • v z.2, z.2)
  rw [add_smul, add_comm (s • v z.2), add_assoc]

theorem path_zero (i : ι) (x : X) (hx : x ∈ (A.chart i).e.source) :
    A.path i x 0 = x := by
  rw [path, A.flight_zero, (A.chart i).e.left_inv hx]

theorem line_continuous (z : E × V) : Continuous (fun t => flight A.velocity t z) := by
  change Continuous fun t : ℝ => (z.1 + t • v z.2, z.2)
  fun_prop

theorem path_continuous (i : ι) (x : X) (t : ℝ)
    (ht : flight A.velocity t ((A.chart i).e x) ∈ (A.chart i).e.target) :
    ContinuousAt (A.path i x) t :=
  ((A.continuousInv i).continuousAt ((A.openTarget i).mem_nhds ht)).comp
    (f := fun s => flight A.velocity s ((A.chart i).e x)) (A.line_continuous _).continuousAt

/-- Rigid coordinate changes intertwine the two straight lines near their
common starting point. No global coordinate transition is needed. -/
theorem germ (i j : ι) (x : X)
    (hi : x ∈ (A.chart i).e.source) (hj : x ∈ (A.chart j).e.source) :
    ∀ᶠ t in 𝓝 (0 : ℝ), A.path i x t = A.path j x t := by
  obtain ⟨Q, b, R, hv, he⟩ := A.change i j x hi hj
  have h0 : flight A.velocity 0 ((A.chart i).e x) ∈ (A.chart i).e.target := by
    rw [A.flight_zero]
    exact (A.chart i).e.map_source hi
  have hp : Tendsto (A.path i x) (𝓝 0) (𝓝 x) := by
    simpa only [A.path_zero i x hi] using (A.path_continuous i x 0 h0).tendsto
  have hstay := (A.line_continuous ((A.chart i).e x)).continuousAt.tendsto
    (x := (0 : ℝ))
  filter_upwards [hp.eventually he, hp.eventually ((A.openSource j).eventually_mem hj),
    hstay.eventually ((A.openTarget i).eventually_mem h0)] with t het hjt hit
  have hy : (A.chart j).e (A.path i x t) = flight A.velocity t ((A.chart j).e x) := by
    rw [het, A.coordinates i x t hit, he.self_of_nhds]
    change (Q (((A.chart i).e x).1 + t • v ((A.chart i).e x).2) + b,
      R ((A.chart i).e x).2) =
      (Q ((A.chart i).e x).1 + b + t • v (R ((A.chart i).e x).2), R ((A.chart i).e x).2)
    rw [map_add, map_smul, hv, add_right_comm]
  exact ((A.chart j).e.left_inv hjt).symm.trans (congrArg (A.chart j).e.symm hy)

/-- All pieces of a single chart line continue one another, whenever the
base point of the new piece lies in the chart. -/
theorem path_shift (i : ι) (x : X) (t : ℝ)
    (ht : flight A.velocity t ((A.chart i).e x) ∈ (A.chart i).e.target) (u : ℝ) :
    A.path i (A.path i x t) (u - t) = A.path i x u := by
  unfold path
  rw [(A.chart i).e.right_inv ht, A.flight_add, sub_add_cancel]

/-- A choice of patch only enters the definition of the step. -/
def index (x : X) : ι := Classical.choose (A.cover x)

theorem mem_patch (x : X) : x ∈ A.patch (A.index x) := Classical.choose_spec (A.cover x)

def step (t : ℝ) (x : X) : X :=
  if |t| < A.scale * r x then A.path (A.index x) x t else x

theorem step_eq (t : ℝ) (x : X) (ht : |t| < A.scale * r x) :
    A.step t x = A.path (A.index x) x t := if_pos ht

theorem start (x : X) : A.step 0 x = x := by
  rw [A.step_eq 0 x (by rw [abs_zero]; exact mul_pos A.pos (A.radius x))]
  exact A.path_zero _ x (A.source _ (A.mem_patch x))

theorem step_germ (i : ι) (x : X) (hi : x ∈ (A.chart i).e.source) :
    ∀ᶠ t in 𝓝 (0 : ℝ), A.path i x t = A.step t x := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < A.scale * r x :=
    (continuous_abs.tendsto 0).eventually
      (gt_mem_nhds (by rw [abs_zero]; exact mul_pos A.pos (A.radius x)))
  filter_upwards [A.germ i _ x hi (A.source _ (A.mem_patch x)), h] with t he ht
  exact he.trans (A.step_eq t x ht).symm

/-- Any admissible chart path is an arc for the same step rule. -/
theorem path_arc (i : ι) (x : X) (hx : x ∈ A.patch i) :
    Arc A.step {t | |t| < A.scale * r x} (A.path i x) := by
  refine ⟨isOpen_lt continuous_abs continuous_const, ?_,
    fun t ht => A.path_continuous i x t (A.stay i x hx t ht), ?_⟩
  · have hI : {t : ℝ | |t| < A.scale * r x} = Ioo (-(A.scale * r x)) (A.scale * r x) :=
      Set.ext fun _ => by simp only [mem_setOf_eq, mem_Ioo, abs_lt]
    rw [hI]
    exact isPreconnected_Ioo
  · intro t ht
    have hstay := A.stay i x hx t ht
    have hsrc : A.path i x t ∈ (A.chart i).e.source := (A.chart i).e.map_target hstay
    have hsub : Tendsto (fun u => u - t) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self] using
        (show Continuous (fun u : ℝ => u - t) by fun_prop).tendsto t
    filter_upwards [hsub.eventually (A.step_germ i _ hsrc)] with u hu
    exact (A.path_shift i x t hstay u).symm.trans hu

theorem step_arc (x : X) :
    Arc A.step {t | |t| < A.scale * r x} (fun t => A.step t x) := by
  have hp := A.path_arc _ x (A.mem_patch x)
  refine ⟨hp.opened, hp.connected, ?_, ?_⟩
  · intro t ht
    apply (hp.cont t ht).congr
    filter_upwards [hp.opened.eventually_mem ht] with u hu
    exact (A.step_eq u x hu).symm
  · intro t ht
    filter_upwards [hp.opened.eventually_mem ht, hp.local_eq t ht] with u hu he
    rw [A.step_eq u x hu, A.step_eq t x ht, he]

theorem speed (x : X) (t : ℝ) (ht : |t| < A.scale * r x) :
    |r (A.step t x) - r x| ≤ |t| := by
  rw [A.step_eq t x ht]
  let i := A.index x
  have hx : x ∈ A.patch i := A.mem_patch x
  have hs := A.stay i x hx t ht
  have hy : A.path i x t ∈ (A.chart i).e.source := (A.chart i).e.map_target hs
  have he := A.coordinates i x t hs
  have hw : ((A.chart i).e (A.path i x t)).2 = ((A.chart i).e x).2 := by
    rw [he]
    rfl
  apply (A.lip i _ _ hy (A.source i hx) hw).trans
  rw [he]
  change ‖((A.chart i).e x).1 + t • v ((A.chart i).e x).2 - ((A.chart i).e x).1‖ ≤ |t|
  rw [add_sub_cancel_left, norm_smul, A.unit, mul_one, Real.norm_eq_abs]

/-- The local launch constructed from chart data alone. -/
def launch : Launch X r where
  step := A.step
  scale := A.scale
  pos := A.pos
  radius := A.radius
  start := A.start
  arc := A.step_arc
  speed := A.speed

theorem away (t : ℝ) (x : X) (ht : ¬ |t| < A.scale * r x) :
    A.launch.step t x = x := if_neg ht

variable [T2Space X]

/-- Uniqueness on the entire short interval removes the dependence of the
launch on the selected patch, including for nonzero times. -/
theorem step_path (i : ι) (x : X) (hx : x ∈ A.patch i) (t : ℝ)
    (ht : |t| < A.scale * r x) : A.launch.step t x = A.path i x t := by
  have h0 : |(0 : ℝ)| < A.scale * r x := by
    rw [abs_zero]
    exact mul_pos A.pos (A.radius x)
  exact (A.step_arc x).unique (A.path_arc i x hx) (a := 0) ⟨h0, h0⟩
    ((A.start x).trans (A.path_zero i x (A.source i hx)).symm) ⟨ht, ht⟩

theorem step_mem (i : ι) (x : X) (hx : x ∈ A.patch i) (t : ℝ)
    (ht : |t| < A.scale * r x) : A.launch.step t x ∈ (A.chart i).e.source := by
  rw [A.step_path i x hx t ht]
  exact (A.chart i).e.map_target (A.stay i x hx t ht)

theorem step_chart (i : ι) (x : X) (hx : x ∈ A.patch i) (t : ℝ)
    (ht : |t| < A.scale * r x) :
    (A.chart i).e (A.launch.step t x) = flight A.velocity t ((A.chart i).e x) := by
  rw [A.step_path i x hx t ht]
  exact A.coordinates i x t (A.stay i x hx t ht)

end FlatAtlas

end Billiards.Development
