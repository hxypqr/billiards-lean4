import Billiards.Compass
import Billiards.PlaneDevelopment
import Billiards.Theorems
import Billiards.AtlasAction

/-!
# The cone theorem from an oriented Euclidean atlas

Each overlap is a rigid change of position and direction on a neighborhood
of the base point, valid simultaneously for all directions. This produces
the measurable angular coordinate, local motion, full time maps, circle
action, chart measures, and holonomy comparisons from the same charts.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Billiards.Cone
open Polygon Development Regular Velocity
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {a : ℝ≥0∞} {r : X → ℝ} {A : DiskSystem μ a r}
    {H : AddSubgroup Direction}

namespace Disks

variable (D : Disks A H) (ha : 0 < a) (hf : a ≠ ⊤)

def plane (i : ℕ) : PlaneChart μ :=
  (A.chart i).plane ha hf (D.opened i) (D.connected i) (D.target i)

theorem cover : μ ≪ Measure.sum (fun i => (D.plane ha hf i).phase.map (D.plane ha hf i).place) := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hz
  have hn (i : ℕ) : μ (B ∩ (A.chart i).e.source) = 0 := by
    rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero] at hz
    have hi := hz i
    change ((D.plane ha hf i).phase.map (D.plane ha hf i).place) B = 0 at hi
    have he : (D.plane ha hf i).phase.map (D.plane ha hf i).place =
        (D.plane ha hf i).c • μ.restrict (A.chart i).e.source :=
      (A.chart i).plane_law ha hf (D.opened i) (D.connected i) (D.target i)
    rw [he, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB] at hi
    exact (mul_eq_zero.mp hi).resolve_left (D.plane ha hf i).pos.ne'
  apply measure_mono_null _ (measure_iUnion_null hn)
  intro x hx
  exact mem_iUnion.mpr ⟨first A x, hx, at_first A x⟩

variable [T2Space X] [IsProbabilityMeasure μ]

def atlas {base : ℕ} (h : ConnectedCharts (D.plane ha hf) base H) : Atlas ℕ D.transport where
  chart := D.plane ha hf
  base := base
  connected := h
  cover := D.cover ha hf
  coord i := by
    filter_upwards [(A.chart i).plane_coordinates ha hf (D.opened i) (D.connected i)
      (D.target i)] with p hp
    obtain ⟨g, hg⟩ := D.compared i _ hp.1
    rw [hp.2] at hg
    exact ⟨g, hg⟩

end Disks

/-- The rigid transition on an open patch includes all angular fibers. -/
structure RigidPatch (chart : ℕ → Chart μ (a • (volume : Measure ℂ).prod angleProbability))
    (U : ℕ → Set ℂ) (i j : ℕ) (θ : Direction) where
  W : Set ℂ
  opened : IsOpen W
  inhabited : W.Nonempty
  left : W ⊆ U i
  b : ℂ
  right : MapsTo (fun z => velocity θ * z + b) W (U j)
  formula : ∀ z ∈ W, ∀ v, (chart i).e.symm (z, v) =
    (chart j).e.symm (velocity θ * z + b, θ + v)

abbrev Change (A : DiskSystem μ a r) := RigidPatch A.chart

/-- In each direction, the two inverse coordinate maps parametrize the
same points above an overlap. Repeated disks are allowed. -/
structure Oriented (A : DiskSystem μ a r) where
  pos : 0 < a
  finite : a ≠ ⊤
  U : ℕ → Set ℂ
  opened : ∀ i, IsOpen (U i)
  connected : ∀ i, IsConnected (U i)
  target : ∀ i, (A.chart i).e.target = U i ×ˢ univ
  transition : ∀ i j x, x ∈ (A.chart i).e.source → x ∈ (A.chart j).e.source →
    ∃ θ : Direction, ∃ C : Change A U i j θ, ((A.chart i).e x).1 ∈ C.W

namespace Oriented

variable (O : Oriented A)

def turns : Set Direction := {θ | ∃ i j, Nonempty (Change A O.U i j θ)}

def holonomy := AddSubgroup.closure O.turns

theorem other {i j : ℕ} {θ : Direction} (C : Change A O.U i j θ) {x : X}
    (hx : x ∈ (A.chart i).e.source) (hw : ((A.chart i).e x).1 ∈ C.W) :
    x ∈ (A.chart j).e.source ∧ (A.chart j).e x =
      (velocity θ * ((A.chart i).e x).1 + C.b, θ + ((A.chart i).e x).2) := by
  have ht : (velocity θ * ((A.chart i).e x).1 + C.b, θ + ((A.chart i).e x).2) ∈
      (A.chart j).e.target := by rw [O.target j]; exact ⟨C.right hw, mem_univ _⟩
  have he := C.formula _ hw ((A.chart i).e x).2
  rw [Prod.mk.eta, (A.chart i).e.left_inv hx] at he
  exact ⟨he.symm ▸ (A.chart j).e.map_target ht,
    (congrArg (A.chart j).e he).trans ((A.chart j).e.right_inv ht)⟩

include O in
theorem same_base {i j : ℕ} {x y : X} (hx : x ∈ (A.chart i).e.source)
    (hy : y ∈ (A.chart i).e.source) (he : ((A.chart i).e x).1 = ((A.chart i).e y).1)
    (h : x ∈ (A.chart j).e.source) : y ∈ (A.chart j).e.source := by
  obtain ⟨θ, C, hw⟩ := O.transition i j x hx h
  exact (O.other C hy (he ▸ hw)).1

def disks : Disks A O.holonomy where
  U := O.U
  opened := O.opened
  connected := O.connected
  target := O.target
  saturated := fun _ _ _ _ hx hy he => ⟨O.same_base hx hy he, O.same_base hy hx he.symm⟩
  transition i j x hi hj := by
    obtain ⟨θ, C, hw⟩ := O.transition i j x hi hj
    have ht : θ ∈ O.turns := ⟨i, j, ⟨C⟩⟩
    exact ⟨⟨θ, AddSubgroup.subset_closure ht⟩, congrArg Prod.snd (O.other C hi hw).2⟩

def rotate (θ : Direction) (p : ℂ × Direction) : ℂ × Direction := (p.1, θ + p.2)

def rotation : AtlasAction ℕ μ (a • (volume : Measure ℂ).prod angleProbability) rotate where
  chart := A.chart
  cover := Disks.covered A
  inverse := A.continuousInv
  zero p := by simp [rotate]
  add s t p := by simp [rotate, add_assoc]
  preserve t := ((MeasurePreserving.id (volume : Measure ℂ)).prod
    (measurePreserving_add_left angleProbability t)).smul_measure a
  continuous p := by unfold rotate; fun_prop
  stay i t := by
    rw [O.target i]
    exact fun _ h => ⟨h.1, mem_univ _⟩
  agree i j x hi hj t := by
    obtain ⟨θ, C, hw⟩ := O.transition i j x hi hj
    rw [(O.other C hi hw).2]
    simp only [rotate, C.formula _ hw, add_left_comm θ t]

def plane : ℕ → PlaneChart μ := O.disks.plane O.pos O.finite

def overlap {i j : ℕ} {θ : Direction} (C : Change A O.U i j θ) :
    Overlap (O.plane i) (O.plane j) θ :=
  Overlap.ofRigid C.opened C.inhabited C.left C.b C.right C.formula

/-- Two changes on a common patch must have the same angle. -/
theorem unique_turn {i j : ℕ} {θ α : Direction}
    (C : Change A O.U i j θ) (B : Change A O.U i j α)
    {z : ℂ} (hz : z ∈ C.W) (hz' : z ∈ B.W) : θ = α := by
  have ht : (z, (0 : Direction)) ∈ (A.chart i).e.target := by
    rw [O.target i]
    exact ⟨C.left hz, mem_univ _⟩
  have h := (A.chart i).e.map_target ht
  have he := (A.chart i).e.right_inv ht
  have hc := (O.other C h (by rw [he]; exact hz)).2
  have hb := (O.other B h (by rw [he]; exact hz')).2
  exact add_right_cancel (congrArg Prod.snd (hc.symm.trans hb))

theorem countable_turns : O.turns.Countable := by
  let T := fun i j => {θ | Nonempty (Change A O.U i j θ)}
  have ht (i j : ℕ) : (T i j).Countable := by
    let C := fun θ : T i j => Classical.choice (show Nonempty (Change A O.U i j θ.val) from
      θ.property)
    have hd : Pairwise (Function.onFun Disjoint (fun θ => (C θ).W)) := by
      intro θ α hne
      exact disjoint_left.mpr fun _ hz hz' =>
        hne (Subtype.ext (O.unique_turn (C θ) (C α) hz hz'))
    exact countable_coe_iff.mp (hd.countable_of_isOpen_disjoint
      (fun θ => (C θ).opened) (fun θ => (C θ).inhabited))
  apply (countable_iUnion fun i => countable_iUnion (ht i)).mono
  rintro θ ⟨i, j, h⟩
  exact mem_iUnion₂.mpr ⟨i, j, h⟩

/-- Every word is the difference of two finite sums of transition angles. -/
theorem countable_holonomy : Countable O.holonomy := by
  letI : Countable O.turns := O.countable_turns.to_subtype
  let val := fun l : List O.turns => (l.map Subtype.val).sum
  let diff := fun p : List O.turns × List O.turns => val p.1 - val p.2
  apply countable_coe_iff.mpr
  apply (countable_range diff).mono
  intro θ h
  change θ ∈ AddSubgroup.closure O.turns at h
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨([⟨x, hx⟩], []), by simp [diff, val]⟩
  | zero => exact ⟨([], []), sub_self _⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨u, v⟩, rfl⟩ := hx
    obtain ⟨⟨s, t⟩, rfl⟩ := hy
    refine ⟨(u ++ s, v ++ t), ?_⟩
    simp only [diff, val, List.map_append, List.sum_append]
    abel
  | neg x _ hx =>
    obtain ⟨⟨u, v⟩, rfl⟩ := hx
    exact ⟨(v, u), (neg_sub (val u) (val v)).symm⟩

theorem connected_charts {base : ℕ} (hp : ∀ i, Chain O.plane base i 0) :
    ConnectedCharts O.plane base O.holonomy := by
  apply ConnectedCharts.of_generators hp (s := O.turns) le_rfl
  rintro θ ⟨i, j, ⟨C⟩⟩
  simpa only [zero_add, neg_zero, add_zero] using
    (((hp i).step (O.overlap C)).append (hp j).reverse)

variable [T2Space X] [BorelSpace X] [NormalSpace X] [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)] {C L : ℝ}

/-- Form the cone flow and its holonomy group directly from oriented disks.
The remaining inputs are base paths with aligned frames, a quadratic tube
estimate, and the spatial regularization with its classical core. -/
theorem criterion {base : ℕ} (hp : ∀ i, Chain O.plane base i 0)
    (hc : QuadraticTubes μ r C) (hL : 0 ≤ L)
    (M : Smoothing ((A.dynamics hc).flow 0)
      (Cutoff.projection μ A.measurable_radius L) 0 O.rotation.action)
    (hk : ∀ i, (O.plane i).ClassicalCore M.core) :
    (∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 μ, Eigenfunction μ A.launch.flow ω f → f = 0) ∧
    (∃ e : angular O.holonomy ≃ₗᵢ[ℂ] invariant (A.dynamics hc),
      ∀ b, ⇑(e b).val =ᵐ[μ] b.val ∘ Disks.dir A) ∧
    (WeaklyMixing μ A.launch.flow ↔ ErgodicFlow μ A.launch.flow) ∧
    (ErgodicFlow μ A.launch.flow ↔ Dense (O.holonomy : Set Direction)) ∧
    (WeaklyMixing μ A.launch.flow ↔ Infinite O.holonomy) := by
  letI : Countable O.holonomy := O.countable_holonomy
  exact main (O.disks.atlas O.pos O.finite (O.connected_charts hp)) A.localFlow hc hL
    (Eventually.of_forall fun _ hx => Launch.complete_continuous A.control
      A.measurable_radius hx) M hk

end Oriented
end Billiards.Cone
