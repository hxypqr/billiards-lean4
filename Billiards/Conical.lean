import Billiards.Surface
import Billiards.GraphApproximation
import Billiards.PolygonRegularity

/-!
# Polar tips and the cone-surface criterion

The polar charts can overlap and the regular part need not be a global
product. A measure bound near each tip gives quadratic tubes for the
actual tangent bundle. Approximation and exchange are tested on smooth
vectors. The flow, circle action and holonomy are those of the flat disks.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Billiards.Cone
open Polygon Regular Velocity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : ℝ≥0∞} {r : X → ℝ}

abbrev Polar := (ℝ × ℝ) × Direction

def polarLaw (β R : ℝ) : Measure Polar :=
  ((Tubes.coneArea β).prod angleProbability).restrict {z | z.1.2 ≤ R}

structure Tips (μ : Measure X) (a : ℝ≥0∞) (r : X → ℝ) where
  n : ℕ
  β : Fin n → ℝ
  angles : ∀ i, 0 ≤ β i
  R : ℝ
  pos : 0 < R
  place : Fin n → Polar → X
  measurable : ∀ i, Measurable (place i)
  radial : ∀ i, ∀ᵐ z ∂polarLaw (β i) R, r (place i z) = z.1.2
  cover : μ.restrict {x | r x ≤ R} ≤
    a • Measure.sum (fun i => (polarLaw (β i) R).map (place i))

namespace Tips
variable (P : Tips μ a r)

def constant := a.toReal * ∑ i, P.β i / 2

theorem quadratic (hm : Measurable r) (ha : a ≠ ⊤) :
    QuadraticTubes μ r P.constant := by
  have hp (i : Fin P.n) := div_nonneg (P.angles i) (show (0 : ℝ) ≤ 2 from zero_le_two)
  apply quadratic_of_bound (mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun i _ => hp i)) P.pos
  intro h h₀ hR
  let B := {x | r x ≤ h}
  have hB : MeasurableSet B := measurableSet_le hm measurable_const
  have hs : B ⊆ {x | r x ≤ P.R} := fun _ hx => le_trans hx hR
  calc
    μ B = μ.restrict {x | r x ≤ P.R} B := by
      rw [Measure.restrict_apply hB, inter_eq_self_of_subset_left hs]
    _ ≤ _ := P.cover B
    _ ≤ ENNReal.ofReal (P.constant * h ^ 2) := by
      rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hB,
        tsum_fintype, constant, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ha, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (hp i) (sq_nonneg _))]
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      rw [Measure.map_apply (P.measurable i) hB, ← Tubes.cone_disk_area (P.angles i) h₀]
      have hsub : P.place i ⁻¹' B ≤ᵐ[polarLaw (P.β i) P.R]
          {z | z.1.2 ≤ h} := by
        filter_upwards [P.radial i] with z hz hb
        exact hz.ge.trans (show r (P.place i z) ≤ h from hb)
      apply (measure_mono_ae hsub).trans
      apply (Measure.restrict_apply_le _ _).trans
      rw [show {z : Polar | z.1.2 ≤ h} = {z : ℝ × ℝ | z.2 ≤ h} ×ˢ univ by ext; simp,
        Measure.prod_prod, measure_univ, mul_one]

end Tips

namespace DiskGeometry

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [NormalSpace X]
    [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    (G : DiskGeometry μ a r) (P : Tips μ a r)

include P in
theorem dynamics : Koopman.Dynamics μ G.system.launch.flow :=
  G.system.dynamics (P.quadratic G.measurable G.finite)

omit [T2Space X] in
theorem supported (L : ℝ) :
    ∀ ε, 0 < ε → ∀ j u, Cutoff.projection μ G.measurable L ε u = 0 →
      Cutoff.projection μ G.measurable L ε (G.oriented.rotation.action.proj j u) = 0 :=
  AngularKernel.supported G.oriented.rotation.action G.oriented.rotation.rotate
    G.oriented.rotation.preserving G.oriented.rotation.action_ae G.measurable
    (fun t => Eventually.of_forall (G.radius_invariant t)) L

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    {S D : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : Submodule ℂ (Graph.Jet (Lp ℂ 2 μ))} {c L : ℝ}

/-- The input identities for regularization here involve smooth data.
In particular no Fourier packet or closed graph inclusion is assumed. -/
theorem criterion {base : ℕ} (hp : ∀ i, Chain G.oriented.plane base i 0)
    (hL : 0 ≤ L) (hc : 0 < c)
    (B : GraphApproximation.Approximation ((G.dynamics P).flow 0)
      (Cutoff.projection μ G.measurable L) 0 G.oriented.rotation.action S D K)
    (hS : ∀ ε, 0 < ε → ∀ u, ‖S ε u‖ ≤ ‖u‖)
    (hD : ∀ ε, 0 < ε → ∀ u, ε * ‖D ε u‖ ≤ c * ‖u‖)
    {tests : Set (Lp ℂ 2 μ)} (hd : Dense tests)
    (hs : ∀ y ∈ tests, Tendsto (fun ε => S ε y) (𝓝[>] 0) (𝓝 y))
    (hr : ∀ y ∈ tests, ∃ b : ℝ, ∀ ε, 0 < ε → ‖D ε y‖ ≤ b)
    (ha : ∀ ε, 0 < ε → ∀ t u, G.oriented.rotation.action.act t (S ε u) =
      S ε (G.oriented.rotation.action.act t u))
    (hsym : ∀ ε, 0 < ε → ∀ x ∈ B.smooth ε, ∀ y ∈ tests, ⟪S ε x, y⟫_ℂ = ⟪x, S ε y⟫_ℂ)
    (hint : ∀ ε, 0 < ε → ∀ δ, 0 < δ → ∀ x ∈ B.smooth ε, ∀ y ∈ B.smooth δ,
      ⟪S δ (D ε x), y⟫_ℂ = ⟪D δ (S ε x), y⟫_ℂ)
    (hrel : ∀ u ∈ K, ∀ w ∈ K, Graph.Relations u w)
    (hk : ∀ i, (G.oriented.plane i).OrientedCore K) :
    (∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 μ, Eigenfunction μ G.system.launch.flow ω f → f = 0) ∧
    (∃ e : angular G.oriented.holonomy ≃ₗᵢ[ℂ] invariant (G.dynamics P),
      ∀ b, ⇑(e b).val =ᵐ[μ] b.val ∘ Disks.dir G.system) ∧
    (WeaklyMixing μ G.system.launch.flow ↔ ErgodicFlow μ G.system.launch.flow) ∧
    (ErgodicFlow μ G.system.launch.flow ↔ Dense (G.oriented.holonomy : Set Direction)) ∧
    (WeaklyMixing μ G.system.launch.flow ↔ Infinite G.oriented.holonomy) := by
  let M := B.smoothing hc hS hD hd hs hr
    (AngularKernel.angular _ S ha) (G.supported L) hsym hint hrel
  exact G.oriented.criterion hp (P.quadratic G.measurable G.finite) hL M
    (fun i => (hk i).classicalCore)

end DiskGeometry
end Billiards.Cone
