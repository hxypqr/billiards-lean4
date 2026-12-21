import Billiards.FlatControl
import Billiards.Parallel

/-!
# A measurable angular coordinate from flat disks

The first disk containing a point selects a frame. The choice depends
only on position, so each piece retains the angular Haar law.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Billiards.Cone
open Polygon Development

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {a : ℝ≥0∞} {r : X → ℝ} {H : AddSubgroup Direction}

abbrev DiskSystem (μ : Measure X) (a : ℝ≥0∞) (r : X → ℝ) :=
  FlatAtlas ℕ μ (a • (volume : Measure ℂ).prod angleProbability) velocity r

structure Disks (A : DiskSystem μ a r) (H : AddSubgroup Direction) where
  U : ℕ → Set ℂ
  opened : ∀ i, IsOpen (U i)
  connected : ∀ i, IsConnected (U i)
  target : ∀ i, (A.chart i).e.target = U i ×ˢ univ
  saturated : ∀ i j x y, x ∈ (A.chart i).e.source → y ∈ (A.chart i).e.source →
    ((A.chart i).e x).1 = ((A.chart i).e y).1 →
    (x ∈ (A.chart j).e.source ↔ y ∈ (A.chart j).e.source)
  transition : ∀ i j x, x ∈ (A.chart i).e.source → x ∈ (A.chart j).e.source →
    ∃ h : H, ((A.chart j).e x).2 = h.val + ((A.chart i).e x).2

namespace Disks
variable {A : DiskSystem μ a r} (D : Disks A H)

theorem covered (A : DiskSystem μ a r) (x : X) : ∃ i, x ∈ (A.chart i).e.source := by
  obtain ⟨i, hi⟩ := A.cover x
  exact ⟨i, A.source i hi⟩

open Classical in
def first (A : DiskSystem μ a r) (x : X) : ℕ := Nat.find (covered A x)

theorem at_first (A : DiskSystem μ a r) (x : X) : x ∈ (A.chart (first A x)).e.source := by
  classical
  exact Nat.find_spec (covered A x)

theorem measurable_piece (A : DiskSystem μ a r) (i : ℕ) :
    MeasurableSet {x | first A x = i} := by
  classical
  have he : {x | first A x = i} = (A.chart i).e.source ∩
      ⋂ j < i, (A.chart j).e.sourceᶜ := by
    ext x
    simp only [mem_setOf_eq, first, Nat.find_eq_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [he]
  exact (A.chart i).source.inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (A.chart j).source.compl)

def dir (A : DiskSystem μ a r) (x : X) : Direction := ((A.chart (first A x)).e x).2

theorem measurable_dir (A : DiskSystem μ a r) : Measurable (dir A) := by
  intro B hB
  have he : dir A ⁻¹' B = ⋃ i, {x | first A x = i} ∩ (A.chart i).e ⁻¹' (Prod.snd ⁻¹' B) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_preimage, exists_eq_left', dir]
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (measurable_piece A i).inter ((A.chart i).law.measurable (measurable_snd hB))

include D in
theorem first_eq (i : ℕ) {x y : X} (hx : x ∈ (A.chart i).e.source)
    (hy : y ∈ (A.chart i).e.source) (he : ((A.chart i).e x).1 = ((A.chart i).e y).1) :
    first A x = first A y := by
  classical
  exact le_antisymm (Nat.find_min' (covered A x)
    ((D.saturated i _ x y hx hy he).mpr (at_first A y)))
    (Nat.find_min' (covered A y) ((D.saturated i _ x y hx hy he).mp (at_first A x)))

def footprint (A : DiskSystem μ a r) (i : ℕ) : Set ℂ :=
  (fun x => ((A.chart i).e x).1) '' {x | first A x = i}

theorem source_of_first (A : DiskSystem μ a r) (i : ℕ) {x : X} (h : first A x = i) :
    x ∈ (A.chart i).e.source := h ▸ at_first A x

include D in
theorem rectangle (i : ℕ) (B : Set Direction) :
    (A.chart i).e '' ({x | first A x = i} ∩ dir A ⁻¹' B) = footprint A i ×ˢ B := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    change first A x = i at hx
    simpa only [mem_preimage, dir, hx] using hb
  · rintro ⟨⟨x, hx, he⟩, hb⟩
    change first A x = i at hx
    have hs := source_of_first A i hx
    have hm := (A.chart i).e.map_source hs
    rw [D.target i] at hm
    have hp : p ∈ (A.chart i).e.target := by
      rw [D.target i]
      exact ⟨he ▸ hm.1, mem_univ _⟩
    have hq := (A.chart i).e.right_inv hp
    have hf := (D.first_eq i hs ((A.chart i).e.map_target hp) (by rw [hq]; exact he)).symm.trans hx
    refine ⟨_, ⟨hf, ?_⟩, hq⟩
    rwa [mem_preimage, dir, hf, hq]

include D in
theorem piece_law (i : ℕ) {B : Set Direction} (hB : MeasurableSet B) :
    μ ({x | first A x = i} ∩ dir A ⁻¹' B) = (a * volume (footprint A i)) * angleProbability B := by
  rw [← (A.chart i).measure_image (fun _ hx => source_of_first A i hx.1)
    ((measurable_piece A i).inter (measurable_dir A hB)), D.rectangle, Measure.smul_apply,
    Measure.prod_prod, smul_eq_mul, mul_assoc]

include D in
theorem global_law {B : Set Direction} (hB : MeasurableSet B) :
    μ (dir A ⁻¹' B) = (∑' i, a * volume (footprint A i)) * angleProbability B := by
  let P := fun i => {x | first A x = i} ∩ dir A ⁻¹' B
  have hu : dir A ⁻¹' B = ⋃ i, P i := by ext x; simp [P]
  have hd : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi.1) hj.1)
  rw [hu, measure_iUnion hd (fun i => (measurable_piece A i).inter (measurable_dir A hB)),
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun i => D.piece_law i hB

include D in
theorem preserve [IsProbabilityMeasure μ] : MeasurePreserving (dir A) μ angleProbability := by
  have hn := D.global_law MeasurableSet.univ
  rw [preimage_univ, measure_univ, measure_univ, mul_one] at hn
  refine ⟨measurable_dir A, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply (measurable_dir A) hB, D.global_law hB, ← hn, one_mul]

include D in
theorem compared (i : ℕ) (x : X) (hx : x ∈ (A.chart i).e.source) :
    ∃ h : H, dir A x = h.val + ((A.chart i).e x).2 :=
  D.transition i _ x hx (at_first A x)

variable [T2Space X]

include D in
theorem step_angle (t : ℝ) (x : X) :
    ∃ h : H, dir A (A.launch.step t x) = h.val + dir A x := by
  by_cases ht : |t| < A.scale * r x
  · obtain ⟨i, hi⟩ := A.cover x
    obtain ⟨g, hg⟩ := D.compared i x (A.source i hi)
    obtain ⟨k, hk⟩ := D.compared i _ (A.step_mem i x hi t ht)
    rw [A.step_chart i x hi t ht] at hk
    refine ⟨k - g, ?_⟩
    rw [hk, hg, AddSubgroup.coe_sub, ← add_assoc, sub_add_cancel]
    rfl
  · exact ⟨0, by simp [A.away t x ht]⟩

include D in
theorem iterated (s : ℝ) (x : X) (n : ℕ) :
    ∃ h : H, dir A ((A.launch.step s)^[n] x) = h.val + dir A x := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨k, hk⟩ := D.step_angle s ((A.launch.step s)^[n] x)
    exact ⟨k + g, by rw [hk, hg, AddSubgroup.coe_add, add_assoc]⟩

include D in
theorem word (t : ℝ) (x : X) : ∃ h : H, dir A (A.launch.flow t x) = h.val + dir A x := by
  by_cases hx : x ∈ A.launch.dom t
  · obtain ⟨n, hn, hg⟩ := ((eventually_gt_atTop 0).and (A.launch.eventually_good t hx)).exists
    have he := A.launch.good_reaches (t / n) n hg
    have hc : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (n : ℝ) * (t / n) = t by field_simp] at he
    rw [A.launch.value he]
    exact D.iterated _ _ _
  · exact ⟨0, by rw [Regular.Launch.flow, dif_neg hx]; simp⟩

def transport [IsProbabilityMeasure μ] : Transport μ A.launch.flow H where
  dir := dir A
  preserve := D.preserve
  word t := Eventually.of_forall (D.word t)

end Disks
end Billiards.Cone
