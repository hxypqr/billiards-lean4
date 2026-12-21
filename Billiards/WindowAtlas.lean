import Billiards.Panel
import Billiards.WallFlow

/-!
# Building a flat launch from measured windows

The admissible set in each window is determined by distance to the
boundary of its Euclidean base. Rigid coordinate changes on all frame
fibers give both the local flight germs and the descent relation.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace Billiards.Polytope.Wall
open Development

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n} {f : Frame E} {c : ι → ℝ}

namespace Window

def safe (B : Window W f) (c : ι → ℝ) (ε : ℝ) : Set W.State :=
  range B.place ∩ {x | ε * W.radius c x ≤ infDist (B.coord x).1 B.Uᶜ}

theorem safe_of_ball (B : Window W f) {ε : ℝ} {x : W.State} (hx : x ∈ range B.place)
    (hb : ball (B.coord x).1 (ε * W.radius c x) ⊆ B.U) : x ∈ B.safe c ε := by
  haveI : Nontrivial E := ⟨Frame.v f, 0, fun hz => by
    have hn := Frame.norm_v f
    simp [hz] at hn⟩
  have hne : B.Uᶜ.Nonempty :=
    nonempty_compl.mpr fun he => NormedSpace.unbounded_univ ℝ E (he ▸ B.bounded)
  exact ⟨hx, (le_infDist hne).mpr fun y hy => le_of_not_gt fun hd =>
    hy (hb (mem_ball.mpr (by rwa [dist_comm])))⟩

theorem measurable_safe (B : Window W f) (c : ι → ℝ) (ε : ℝ) :
    MeasurableSet (B.safe c ε) :=
  B.embedding.isOpen_range.measurableSet.inter
    (measurableSet_le (measurable_const.mul (W.radius_continuous c).measurable)
      ((continuous_infDist_pt _).measurable.comp B.coord_measurable.fst))

theorem stay (B : Window W f) {ε : ℝ} {x : W.State} (hx : x ∈ B.safe c ε)
    {t : ℝ} (ht : |t| < ε * W.radius c x) :
    (B.coord x).1 + t • Frame.v (B.coord x).2 ∈ B.U := by
  by_contra hn
  have hd := infDist_le_dist_of_mem (x := (B.coord x).1)
    (show _ ∈ B.Uᶜ from hn)
  rw [dist_self_add_right, norm_smul, Frame.norm_v, mul_one, Real.norm_eq_abs] at hd
  exact (ht.trans_le hx.2).not_ge hd

def Matches (B D : Window W f) (x : W.State) (L : E ≃ₗᵢ[ℝ] E) (b : E) :=
  ∀ᶠ z in 𝓝 (B.coord x).1, ∀ k : Frame E, z ∈ B.U ∧ L z + b ∈ D.U ∧
    B.put (z, k) = D.put (L z + b, Frame.map L.toLinearIsometry k)

theorem comparison {B D : Window W f} {y : W.State} {L : E ≃ₗᵢ[ℝ] E} {b : E}
    (hy : y ∈ range B.place)
    (he : ∀ k : Frame E, (B.coord y).1 ∈ B.U ∧ L (B.coord y).1 + b ∈ D.U ∧
      B.put ((B.coord y).1, k) =
        D.put (L (B.coord y).1 + b, Frame.map L.toLinearIsometry k)) :
    y ∈ range D.place ∧ D.coord y =
      (L (B.coord y).1 + b, Frame.map L.toLinearIsometry (B.coord y).2) := by
  obtain ⟨_, ht, hm⟩ := he (B.coord y).2
  rw [Prod.mk.eta, show B.put (B.coord y) = y from B.partialMap.left_inv hy] at hm
  have hr : (L (B.coord y).1 + b, Frame.map L.toLinearIsometry (B.coord y).2) ∈
      D.partialMap.target := ⟨ht, mem_univ _⟩
  exact ⟨hm.symm ▸ D.partialMap.map_target hr,
    (congrArg D.coord hm).trans (D.partialMap.right_inv hr)⟩

def reframe (L : E ≃ₗᵢ[ℝ] E) : Frame E ≃ᵐ Frame E where
  toFun := Frame.map L.toLinearIsometry
  invFun := Frame.map L.symm.toLinearIsometry
  left_inv _ := Frame.ext (L.symm_apply_apply _) (L.symm_apply_apply _)
  right_inv _ := Frame.ext (L.apply_symm_apply _) (L.apply_symm_apply _)
  measurable_toFun := (Frame.continuous_map _).measurable
  measurable_invFun := (Frame.continuous_map _).measurable

end Window

structure Cover (B : κ → Window W f) (c : ι → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  radius : ∀ x, 0 < W.radius c x
  cover : ∀ x, ∃ i, x ∈ (B i).safe c ε
  distance : ∀ i x y, x ∈ range (B i).place → y ∈ range (B i).place →
    dist (W.position x) (W.position y) ≤ dist ((B i).coord x).1 ((B i).coord y).1
  change : ∀ i j x, x ∈ range (B i).place → x ∈ range (B j).place →
    ∃ L b, (B i).Matches (B j) x L b

namespace Cover
variable {B : κ → Window W f} {ε : ℝ} (C : Cover B c ε)

def system : System κ W c f (density Ω) where
  chart i := (B i).chart
  openSource i := (B i).embedding.isOpen_range
  openTarget i := (B i).opened.prod isOpen_univ
  continuousInv i := (B i).continuous_put
  velocity := measurable_subtype_coe.fst
  unit := Frame.norm_v
  scale := ε
  pos := C.pos
  radius := C.radius
  measurable_radius := (W.radius_continuous c).measurable
  patch i := (B i).safe c ε
  measurable_patch i := (B i).measurable_safe c ε
  cover := C.cover
  source _ := inter_subset_left
  stay i x hx t ht := ⟨(B i).stay hx ht, mem_univ _⟩
  lip i x y hx hy _ := by
    have he := (lipschitz_infDist_pt (skeleton Ω n c)).dist_le_mul (W.position x) (W.position y)
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at he
    exact he.trans ((C.distance i x y hx hy).trans_eq (dist_eq_norm_sub _ _))
  change i j x hi hj := by
    obtain ⟨L, b, h⟩ := C.change i j x hi hj
    refine ⟨L, b, Window.reframe L, fun _ => rfl, ?_⟩
    have hs := (B i).embedding.isOpen_range.mem_nhds hi
    have ht := ((B i).continuous_coord.continuousAt hs).fst
    filter_upwards [hs, ht.eventually h] with y hy he
    exact (Window.comparison (B := B i) (D := B j) (L := L) (b := b) hy he).2

include C in
theorem base (i : κ) (x y : W.State) (hx : x ∈ range (B i).place)
    (hy : y ∈ range (B i).place) (he : ((B i).coord x).1 = ((B i).coord y).1) :
    W.position x = W.position y := by
  have h := C.distance i x y hx hy
  rw [he, dist_self] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

theorem full : C.system.Full := fun _ _ hz _ => ⟨hz.1, mem_univ _⟩

theorem fibers : C.system.FrameFibers where
  change i j x hx hj := by
    obtain ⟨L, b, h⟩ := C.change i j x hx hj
    refine ⟨L, b, ?_⟩
    intro y hy he
    apply Window.comparison (B := B i) (D := B j) (L := L) (b := b) hy
    change ((B i).coord x).1 = ((B i).coord y).1 at he
    rw [← he]
    exact h.self_of_nhds
  saturated i x y hx hy he := by
    refine ⟨hy, ?_⟩
    change ((B i).coord x).1 = ((B i).coord y).1 at he
    change ε * W.radius c y ≤ infDist ((B i).coord y).1 (B i).Uᶜ
    rw [← he, Wall.radius, ← C.base i x y hx.1 hy he]
    exact hx.2
  radius i x y hx hy he := congrArg (fun z => infDist z (skeleton Ω n c)) (C.base i x y hx hy he)

end Cover
end Billiards.Polytope.Wall
