import Billiards.Double
import Billiards.Theorems

/-!
# Polygonal criterion with the actual vertex tube bound

Use normalized area on either open sheet. It is enough that the intrinsic
radius dominate Euclidean distance to a nonempty finite set of vertices.
The exceptional set can include the entire seam.
-/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped ENNReal
namespace Billiards.Polygon.Double.Sheets
open Regular

variable {X : Type*} [MeasurableSpace X] {Ω : Set ℂ} (D : Sheets Ω X) (T : Table Ω)
    {V : Set ℂ} {r : X → ℝ}

theorem position_law :
    D.measure.map (fun x => (D.fold x).1.val) =
      (volume (interior Ω))⁻¹ • (volume : Measure ℂ).restrict (interior Ω) := by
  have h : MeasurePreserving Subtype.val (Polytope.positionProbability Ω)
      ((volume (interior Ω))⁻¹ • (volume : Measure ℂ).restrict (interior Ω)) :=
    (measurePreserving_subtype_coe isOpen_interior.measurableSet).smul_measure _
  exact (h.comp ((measurePreserving_fst (ν := angleProbability)).comp D.preserve)).map_eq

include T in
theorem vertex_tubes (hf : V.Finite) (hne : V.Nonempty)
    (hr : ∀ᵐ x ∂D.measure, infDist (D.fold x).1.val V ≤ r x) :
    ∃ C, QuadraticTubes D.measure r C := by
  letI := hf.fintype
  let s := fun i : V => ({i.val} : Set ℂ)
  have he : ⋃ i, s i = V := by
    ext z
    simp [s]
  have hd (i : V) : ∃ (W : Submodule ℝ ℂ) (p : ℂ),
      (∀ y ∈ s i, y - p ∈ W) ∧ Module.finrank ℝ W + 2 ≤ Module.finrank ℝ ℂ := by
    exact ⟨⊥, i.val, by simp [s], by simp [Complex.finrank_real_complex]⟩
  let a := (volume (interior Ω))⁻¹
  have ha : a ≠ ∞ := ENNReal.inv_ne_top.mpr
    (isOpen_interior.measure_ne_zero volume T.connected.nonempty)
  have ha₀ : a ≠ 0 := ENNReal.inv_ne_zero.mpr (T.bounded.subset interior_subset).measure_lt_top.ne
  have hμ : D.measure.map (fun x => (D.fold x).1.val) ≤ ENNReal.ofReal a.toReal • volume := by
    rw [D.position_law, ENNReal.ofReal_toReal ha]
    intro A
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
  obtain ⟨C, hC, hb⟩ := Tubes.quadratic_folded s (fun _ => Bornology.isBounded_singleton)
    hd (by rwa [he]) (measurable_subtype_coe.comp (measurable_fst.comp D.fold_meas))
    (ENNReal.toReal_pos ha₀ ha) hμ (r := r) (by rwa [he])
  exact ⟨C, quadratic_of_bound hC.le zero_lt_one hb⟩

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ} {R L : ℝ}
    [TopologicalSpace X] [BorelSpace X] [NormalSpace X]
    [D.measure.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 D.measure)]
    {φ : ℝ → Phase Ω → Phase Ω} {ψ : ℝ → X → X}
    {τ : ℝ} [Fact (0 < τ)] {U : Fourier.Action τ (Lp ℂ 2 D.measure)}
    {Z : Set X}

/-- The atlas, tube bound, angular law, collision lists and all nonzero
frequency estimates are derived here. The regular flow, single-seam laws
and untwisted smoothing data on its geometric realization remain inputs. -/
theorem main (G : Disks Ω a R)
    (h : ∀ t, ∀ᵐ x ∂D.measure, D.fold (ψ t x) = φ t (D.fold x))
    (F : LocalFlow D.measure ψ r) (hf : V.Finite) (hne : V.Nonempty)
    (hr : ∀ᵐ x ∂D.measure, infDist (D.fold x).1.val V ≤ r x)
    (hL : 0 ≤ L) (ho : ∀ᵐ x ∂D.measure, x ∈ F.complete → Continuous fun t => ψ t x)
    (hm : ∀ t, Measurable (φ t)) (hZ : MeasurableSet Z)
    (hl : ∀ p, D.first p ∉ Z) (hb : ∀ p, D.second p ∉ Z)
    (hU : Itineraries.Unfolding F Z (Prod.snd ∘ D.fold) (fun u i => reflect (a i) u))
    (M : ∀ d : Koopman.Dynamics D.measure ψ,
      Smoothing (d.flow 0) (Cutoff.projection D.measure F.radius L) 0 U)
    (hs : ∀ d, (D.diskAtlas T G h).sheet.ClassicalCore (M d).core)
    (he : ∀ d i, ((D.diskAtlas T G h).side i).ClassicalCore (M d).core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) φ Prod.snd a β := by
  letI := D.probability_of_table T
  letI : NeZero (volume.restrict (halfDisk R)) :=
    ⟨fun hz => (halfDisk_positive G.radius).ne' (Measure.restrict_eq_zero.mp hz)⟩
  obtain ⟨C, hc⟩ := D.vertex_tubes T hf hne hr
  let d := F.dynamics_of_complete hc ho
  exact Polygon.main F hc hL ho (M d) T.connected.nonempty T.bounded (D.diskAtlas T G h)
    hm (D.null_of_off_sheets hZ hl hb) hU (hs d) (he d) hturn

end Billiards.Polygon.Double.Sheets
