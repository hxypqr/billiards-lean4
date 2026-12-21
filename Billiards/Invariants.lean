import Billiards.Polytope

/-!
# The zero-frequency eigenspace for polytope billiards

The analytical input factors each invariant function through the velocity with
invariance under the individual mirrors. Closed-group invariance follows by
continuity in measure. For the converse only the countable group of finite
words is needed, so its equalities may be imposed on a common conull set.
-/

open MeasureTheory Filter Function
open Billiards.Reflection

namespace Billiards.Polytope

variable {E ι S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace S] {ν : Measure S} {n : ι → E} {Φ : ℝ → S → S}
    {v : S → Metric.sphere (0 : E) 1}

/-- A finite collision word preserves the angular datum even when the word
is chosen after the phase point. There is no uncountable intersection of
full-measure sets over the compact group or over time. -/
theorem invariant_of_words [Finite ι]
    (hv : MeasurePreserving v ν (sphericalProbability E))
    (hword : VelocityWords n ν Φ v)
    {a : Metric.sphere (0 : E) 1 → ℂ}
    (ha : ∀ g ∈ reflectionGroup n, ∀ᵐ u ∂sphericalProbability E, a (g • u) = a u)
    (t : ℝ) : ∀ᵐ s ∂ν, a (v (Φ t s)) = a (v s) := by
  letI : Countable (reflectionGroup n) :=
    Velocity.countable_generated (Set.finite_range (fun i => mirror (n i))).countable
  have hall : ∀ᵐ u ∂sphericalProbability E, ∀ g : reflectionGroup n, a (g.val • u) = a u :=
    ae_all_iff.mpr fun g => ha g.val g.property
  filter_upwards [hword t, hv.quasiMeasurePreserving.ae hall] with s hs h
  obtain ⟨g, hg, he⟩ := hs
  have hv' : v (Φ t s) = g • v s := Subtype.ext he
  rw [hv']
  exact h ⟨g, hg⟩

/-- The invariant L² functions are precisely the pullbacks of angular L²
functions fixed almost everywhere by each member of the closed reflection group. -/
theorem invariant_iff [Finite ι] [Nontrivial E]
    (hv : MeasurePreserving v ν (sphericalProbability E))
    (hword : VelocityWords n ν Φ v)
    (hflat : VelocityFactorization n ν Φ v)
    (hp : ∀ t, MeasurePreserving (Φ t) ν ν)
    {f : S → ℂ} (hf : MemLp f 2 ν) :
    (∀ t, ∀ᵐ s ∂ν, f (Φ t s) = f s) ↔
      ∃ a : Metric.sphere (0 : E) 1 → ℂ, MemLp a 2 (sphericalProbability E) ∧
        f =ᵐ[ν] a ∘ v ∧ ∀ g ∈ (reflectionGroup n).topologicalClosure,
          ∀ᵐ u ∂sphericalProbability E, a (g • u) = a u := by
  constructor
  · intro hi
    obtain ⟨a, ha, he, hfix⟩ := hflat f hf hi
    refine ⟨a, ha, he, fun g hg => ?_⟩
    refine Velocity.ae_fixed_closure (U := Set.range fun j => mirror (n j))
      ha.aemeasurable ?_ hg
    rintro _ ⟨j, rfl⟩
    exact hfix j
  · rintro ⟨a, _, he, hfix⟩ t
    have h := invariant_of_words hv hword
      (fun g hg => hfix g ((reflectionGroup n).le_topologicalClosure hg)) t
    filter_upwards [(hp t).quasiMeasurePreserving.ae he, h, he] with s hs hvel hs'
    exact hs.trans (hvel.trans hs'.symm)

/-- The angular representative is unique as an L² class. The embedding
appearing here is isometric by `Lp.isometry_compMeasurePreserving`. -/
theorem invariant_L2_iff [Finite ι] [Nontrivial E]
    (hv : MeasurePreserving v ν (sphericalProbability E))
    (hword : VelocityWords n ν Φ v)
    (hflat : VelocityFactorization n ν Φ v)
    (hp : ∀ t, MeasurePreserving (Φ t) ν ν)
    (f : Lp ℂ 2 ν) :
    (∀ t, ∀ᵐ s ∂ν, f (Φ t s) = f s) ↔
      ∃! a : Lp ℂ 2 (sphericalProbability E),
        f = Lp.compMeasurePreserving v hv a ∧
        ∀ g ∈ (reflectionGroup n).topologicalClosure,
          ∀ᵐ u ∂sphericalProbability E, a (g • u) = a u := by
  rw [invariant_iff hv hword hflat hp (Lp.memLp f)]
  constructor
  · rintro ⟨a, ha, he, hi⟩
    have hrep := ha.coeFn_toLp
    have heq : f = Lp.compMeasurePreserving v hv (ha.toLp a) := by
      apply Lp.ext
      exact he.trans ((hv.quasiMeasurePreserving.ae_eq_comp hrep).symm.trans
        (Lp.coeFn_compMeasurePreserving _ hv).symm)
    refine ⟨ha.toLp a, ⟨heq, ?_⟩, ?_⟩
    · intro g hg
      filter_upwards [(tendsto_smul_ae (sphericalProbability E) g).eventually hrep,
        hi g hg, hrep] with u hgu h hu
      exact hgu.trans (h.trans hu.symm)
    · rintro b ⟨hb, _⟩
      exact (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) hv).injective
        (hb.symm.trans heq)
  · rintro ⟨a, ⟨he, hi⟩, _⟩
    refine ⟨a, Lp.memLp a, ?_, hi⟩
    rw [he]
    exact Lp.coeFn_compMeasurePreserving _ hv

end Billiards.Polytope
