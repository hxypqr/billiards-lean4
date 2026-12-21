import Billiards.Product
import Billiards.Sections
import Billiards.Covariance
import Billiards.MeanZero

/-!
# From time spectrum to ergodicity of the synchronous product

The centered sections of an invariant event define a compact positive
covariance operator on the original L² space. It intertwines the flow
and kills constants. No spectral theorem for arbitrary measure-preserving
actions is assumed.
-/

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Billiards.Koopman.Dynamics

open Billiards.Velocity Billiards.MeanZero

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}
  [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
  (D : Dynamics μ φ)

theorem sections_constant
    (hspec : ∀ (ω : ℝ) (f : Lp ℂ 2 μ),
      (∀ t, D.pull t f = Complex.exp (Complex.I * ω * t) • f) →
      ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c)
    {g : X → Lp ℂ 2 μ} (hg : MemLp g 2 μ)
    (he : ∀ t, ∀ᵐ x ∂μ, g (φ t x) = D.pull (-t) (g x)) :
    ∀ᵐ x ∂μ, ∃ c : ℂ, ∀ᵐ y ∂μ, g x y = c := by
  let k := fun x => center μ (g x)
  have hk : MemLp k 2 μ := hg.continuousLinearMap_comp (center μ)
  have heq (t : ℝ) : ∀ᵐ x ∂μ, k (φ (-t) x) = unitary D t (k x) := by
    filter_upwards [he (-t)] with x hx
    simp only [k, hx, neg_neg, center_pull, unitary_apply]
  have hcomm (t : ℝ) (v : Lp ℂ 2 μ) :
      Covariance.covariance μ k (D.pull t v) = D.pull t (Covariance.covariance μ k v) :=
    Covariance.commutes hk (unitary D t) (D.preserve (-t)) (heq t) v
  have hkill : Covariance.covariance μ k (Lp.const 2 μ (1 : ℂ)) = 0 :=
    Covariance.annihilates hk _ (Eventually.of_forall fun x => inner_center (g x))
  have hz := MeanZero.compact_eq_zero D hspec _ (Covariance.compact hk) hcomm hkill
  filter_upwards [(Covariance.eq_zero_iff hk).mp hz] with x hx
  exact (center_zero_iff (g x)).mp hx

include D

/-- The vanishing assumption concerns only nonzero frequencies. -/
theorem weaklyMixing_iff_ergodic
    (hzero : ∀ ω : ℝ, ω ≠ 0 → ∀ f : Lp ℂ 2 μ, Eigenfunction μ φ ω f → f = 0) :
    WeaklyMixing μ φ ↔ ErgodicFlow μ φ := by
  refine ⟨WeaklyMixing.ergodic, fun herg B hB hInv => ?_⟩
  have hspec (ω : ℝ) (f : Lp ℂ 2 μ)
      (h : ∀ t, D.pull t f = Complex.exp (Complex.I * ω * t) • f) :
      ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c := by
    have he : Eigenfunction μ φ ω f := (D.fixed_iff_ae ω f).mp ((D.fixed_iff ω f).mpr h)
    by_cases hw : ω = 0
    · apply herg.ae_constant (Lp.stronglyMeasurable f).measurable
      intro t
      simpa only [hw, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
        using he t
    · rw [hzero ω hw f he]
      exact ⟨0, Lp.coeFn_zero ℂ 2 μ⟩
  obtain ⟨g, hg, hrepr, he⟩ := Sections.exists_equivariant_sections D hB hInv
  exact D.trivial_of_sections herg hB hg hrepr he (D.sections_constant hspec hg he)

end Billiards.Koopman.Dynamics
