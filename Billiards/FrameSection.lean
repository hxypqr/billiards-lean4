import Billiards.Projection

/-!
# A measurable section of the first frame column

A single Householder reflection transports a reference frame to a
prescribed velocity. The explicit reflection formula is measurable
even at the reference velocity, where its normal vanishes.
-/

noncomputable section
open MeasureTheory Metric
open scoped RealInnerProductSpace
open Billiards.Reflection

namespace Billiards.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => Metric.sphere (0 : E) 1


/-- A reference pair exists as soon as the ambient dimension exceeds one. -/
theorem exists_frame (hdim : 1 < Module.rank ℝ E) : Nonempty (Frame E) := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  let U := ℝ ∙ x
  have hU : U ≠ ⊤ := by
    intro h
    apply hdim.not_ge
    apply Module.rank_le_one_iff_top_isPrincipal.mpr
    exact ⟨x, h.symm⟩
  letI : Nontrivial Uᗮ := Submodule.nontrivial_iff_ne_bot.mpr
    (mt Submodule.orthogonal_eq_bot_iff.mp hU)
  obtain ⟨y, hy⟩ := exists_norm_eq Uᗮ zero_le_one
  refine ⟨⟨(x, y.val), ?_, ?_, ?_⟩⟩
  · rw [real_inner_self_eq_norm_sq, hx, one_pow]
  · rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, hy, one_pow]
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property

/-- Transport the reference pair by the reflection taking its first
column to the requested unit velocity. At the reference velocity the
normal is zero and the reflection is the identity. -/
def complete (k : Frame E) (x : S) : Frame E :=
  reflect (v k - x.val) k

@[simp] theorem first_complete (k : Frame E) (v : S) : first (complete k v) = v := by
  apply Subtype.ext
  exact Submodule.reflection_sub ((norm_v k).trans (mem_sphere_zero_iff_norm.mp v.property).symm)

theorem first_surjective (k : Frame E) : Function.Surjective (first (E := E)) :=
  fun x => ⟨complete k x, first_complete k x⟩

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurable_mirror (x : E) : Measurable (fun u : E => mirror u x) := by
  simp only [mirror, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, neg_sub]
  change Measurable (fun u : E => x - (2 : ℕ) • (⟪u, x⟫ / ‖u‖ ^ 2) • u)
  have h : Measurable (fun u : E => ⟪u, x⟫) :=
    (continuous_id.inner continuous_const).measurable
  fun_prop

theorem measurable_complete (k : Frame E) : Measurable (complete k) := by
  have hn : Measurable (fun x : S => v k - x.val) :=
    (continuous_const.sub continuous_subtype_val).measurable
  exact (((measurable_mirror (v k)).comp hn).prodMk
    ((measurable_mirror (w k)).comp hn)).subtype_mk

/-- The first-column map itself supplies the measurable inverse on the
range of the selection. -/
theorem complete_embedding [FiniteDimensional ℝ E] (k : Frame E) :
    MeasurableEmbedding (complete k) := by
  have he : Set.range (complete k) = {j : Frame E | complete k (first j) = j} := by
    ext j
    exact ⟨fun ⟨x, h⟩ => by simp [← h], fun h => ⟨first j, h⟩⟩
  apply MeasurableEmbedding.of_measurable_inverse (measurable_complete k) _
    continuous_first.measurable (first_complete k)
  rw [he]
  exact measurableSet_eq_fun ((measurable_complete k).comp continuous_first.measurable)
    measurable_id

/-- Complete the velocity to a two-frame without changing the base point. -/
def completePhase {Y : Type*} (k : Frame E) : Y × ↥(Metric.sphere (0 : E) 1) → Y × Frame E :=
  Prod.map id (complete k)

theorem measurable_completePhase {Y : Type*} [MeasurableSpace Y] (k : Frame E) :
    Measurable (completePhase (Y := Y) k) :=
  measurable_id.prodMap (measurable_complete k)

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem project_completePhase {Y : Type*} (k : Frame E)
    (z : Y × ↥(Metric.sphere (0 : E) 1)) : project (completePhase k z) = z :=
  Prod.ext rfl (first_complete k z.2)

end Billiards.Frame
