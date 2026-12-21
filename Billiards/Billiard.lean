import Billiards.Vertices
import Billiards.LocalFlight
import Billiards.PolygonRegularity
import Billiards.Seam

/-!
# A polygonal flow defined by continuation and folding

The physical time maps are constructed using the first sheet. Local
symmetry gives the same answer on the second sheet. The only flight rule
needed as input acts for short times, before maximal continuation.
-/

noncomputable section
open MeasureTheory Filter Set Topology
namespace Billiards.Polygon.Double.Sheets
open Regular

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {Ω : Set ℂ}
    (D : Sheets Ω X) (T : Table Ω) {n : ℕ} {a : Fin (n + 1) → ℝ}
    {β : Fin n → ℝ} {r : X → ℝ} {Z : Set X} (L : Launch X r)

/-- The physical table flow, extended by the identity after exit. -/
def billiard (t : ℝ) (p : Phase Ω) : Phase Ω :=
  D.fold (L.flow t (D.first p))

theorem straight (hs : ∀ x, Seam.StraightAt D T Z a (fun t => L.step t x))
    [T2Space X] (x : X) :
    Seam.StraightAt D T Z a (fun t => L.flow t x) := by
  obtain ⟨U, hu, h₀, hU⟩ := hs x
  let I := {t : ℝ | |t| < L.scale * r x}
  have hi : IsOpen I := isOpen_lt continuous_id.abs continuous_const
  have hz : (0 : ℝ) ∈ I := by simpa [I] using mul_pos L.pos (L.radius x)
  have eq (t : ℝ) (ht : t ∈ I) : L.flow t x = L.step t x := L.value (L.short ht)
  refine ⟨U ∩ I, hu.inter hi, ⟨h₀, hz⟩, ?_⟩
  rcases hU with ⟨y, θ, e, h, he⟩ | ⟨i, W, z, v, hw⟩
  · exact Or.inl ⟨y, θ, e, h, fun t ht =>
      ⟨(he t ht.1).1, (eq t ht.2).trans (he t ht.1).2⟩⟩
  · refine Or.inr ⟨i, W, z, v, ?_⟩
    intro t ht
    dsimp only
    rw [eq t ht.2]
    exact hw t ht.1

variable [T2Space X] (S : L.Symmetry)
    (deck : ∀ p, S.map (D.first p) = D.second p)
    (fixed : ∀ x, D.fold (S.map x) = D.fold x)
    (control : L.Control D.measure)

include control in
theorem measurable_billiard (t : ℝ) : Measurable (D.billiard L t) :=
  D.fold_meas.comp ((control.measurable t).comp D.first_meas)

include deck fixed control in
theorem intertwine (t : ℝ) :
    ∀ᵐ x ∂D.measure, D.fold (L.flow t x) = D.billiard L t (D.fold x) := by
  rw [ae_iff]
  apply D.null_of_off_sheets
  · exact (measurableSet_eq_fun (D.fold_meas.comp (control.measurable t))
      ((D.measurable_billiard L control t).comp D.fold_meas)).compl
  · intro p
    exact not_not.mpr (by rw [D.fold_first]; rfl)
  · intro p
    apply not_not.mpr
    rw [D.fold_second, ← deck p, S.flow, fixed]
    rfl

variable [BorelSpace X] [NormalSpace X] [D.measure.WeaklyRegular]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 D.measure)]
    {V : Set ℂ} {R κ τ : ℝ} [Fact (0 < τ)] {U : Fourier.Action τ (Lp ℂ 2 D.measure)}
    (G : Disks Ω a R)

include deck fixed control in
/-- A criterion whose conclusion concerns the physical time maps generated
by `L.step`. The metric gluing, local rules, and spatial regularization
on the resulting realization are still hypotheses. -/
theorem criterion_of_launch
    (hr : Measurable r) (hf : V.Finite) (hne : V.Nonempty)
    (hd : ∀ᵐ x ∂D.measure, Metric.infDist (D.fold x).1.val V ≤ r x)
    (hκ : 0 ≤ κ) (hZ : MeasurableSet Z)
    (hl : ∀ p, D.first p ∉ Z) (hb : ∀ p, D.second p ∉ Z)
    (hs : ∀ x, Seam.StraightAt D T Z a (fun t => L.step t x))
    (M : ∀ d : Koopman.Dynamics D.measure L.flow,
      Smoothing (d.flow 0) (Cutoff.projection D.measure hr κ) 0 U)
    (h₁ : ∀ d, (D.diskAtlas T G (D.intertwine L S deck fixed control)).sheet.OrientedCore
      (M d).core)
    (h₂ : ∀ d i, ((D.diskAtlas T G (D.intertwine L S deck fixed control)).side i).OrientedCore
      (M d).core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) (D.billiard L) Prod.snd a β := by
  let F := Launch.localFlow control hr
  have hu : Itineraries.Unfolding F Z (Prod.snd ∘ D.fold) (fun u i => reflect (a i) u) :=
    D.unfolding T hl hb fun x _ => D.straight T L hs x
  exact D.main T G (D.intertwine L S deck fixed control) F hf hne hd hκ
    (Eventually.of_forall fun _ hx => Launch.complete_continuous control hr hx)
    (D.measurable_billiard L control) hZ hl hb hu M
    (fun d => (h₁ d).classicalCore) (fun d i => (h₂ d i).classicalCore) hturn

end Billiards.Polygon.Double.Sheets
