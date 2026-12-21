import Billiards.Main
import Billiards.Piston

/-!
# The piston and regular simplices

We apply the phase-space criterion to the two families of normal vectors.
The dynamical hypotheses enter through `Polytope.Criterion`.
-/

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory Set
open Billiards.Reflection Billiards.Velocity Billiards.Polytope

namespace Billiards

/-- The orientation of individual normals does not affect the test. -/
theorem Polytope.Criterion.weakMixing_iff_of_sign {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {Φ : ℝ → Z Ω → Z Ω}
    {u n : ι → E} (H : Criterion u Ω Φ) (hu : ∀ i, u i = n i ∨ u i = -n i) :
    WeaklyMixing (phaseProbability Ω) Φ ↔
      Infinite (reflectionGroup n) ∧ (facetGraph n).Connected := by
  have hr : (fun i => mirror (u i)) = (fun i => mirror (n i)) := by
    funext i
    rcases hu i with h | h
    · rw [h]
    rw [h, ← neg_one_smul ℝ (n i)]
    exact congrArg (fun W : Submodule ℝ E => Wᗮ.reflection)
      (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0)) (n i))
  have hg : facetGraph u = facetGraph n := by
    apply SimpleGraph.ext
    funext i j
    change (i ≠ j ∧ ⟪u i, u j⟫ ≠ 0) = (i ≠ j ∧ ⟪n i, n j⟫ ≠ 0)
    rcases hu i with hi | hi <;> rcases hu j with hj | hj <;> simp [hi, hj]
  rw [H.weakMixing_iff, hg, reflectionGroup, reflectionGroup, hr]

/-- A nonzero constant change of speed traverses all the original times. -/
theorem Velocity.ErgodicFlow.rescale_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : ℝ → X → X) {s : ℝ} (hs : s ≠ 0) :
    ErgodicFlow μ (fun t => ψ (s * t)) ↔ ErgodicFlow μ ψ := by
  constructor
  · exact fun h A hA hi => h A hA (fun t => hi (s * t))
  · intro h A hA hi
    apply h A hA
    intro t
    simpa only [mul_div_cancel₀ t hs] using hi (t / s)

theorem WeaklyMixing.rescale_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : ℝ → X → X) {s : ℝ} (hs : s ≠ 0) :
    WeaklyMixing μ (fun t => ψ (s * t)) ↔ WeaklyMixing μ ψ :=
  ErgodicFlow.rescale_iff (μ.prod μ) (diagonalFlow ψ) hs

namespace Piston

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {m : ℝ}
    {Ω : Set (Space ι)} {Φ : ℝ → Z Ω → Z Ω}

/-- At least two gas particles are needed for the collision-pair test.
The signs may be chosen independently to give the outward normals. -/
theorem weakMixing_iff_mass_ne_one_of_sign (hm : 0 < m)
    {u : ι × Bool → Space ι} (H : Criterion u Ω Φ)
    (hu : ∀ i, u i = normal m i ∨ u i = -normal m i) :
    WeaklyMixing (phaseProbability Ω) Φ ↔ m ≠ 1 := by
  rw [H.weakMixing_iff_of_sign hu, and_iff_left (normal_graph_connected hm),
    ← not_finite_iff_infinite, finite_iff_mass_one hm]

/-- In the normal convention of the collision model, mass one is the
unique exception to weak mixing. -/
theorem weakMixing_iff_mass_ne_one (hm : 0 < m) (H : Criterion (normal m) Ω Φ) :
    WeaklyMixing (phaseProbability Ω) Φ ↔ m ≠ 1 :=
  weakMixing_iff_mass_ne_one_of_sign hm H fun _ => Or.inl rfl

theorem ergodic_iff_mass_ne_one (hm : 0 < m) (H : Criterion (normal m) Ω Φ) :
    ErgodicFlow (phaseProbability Ω) Φ ↔ m ≠ 1 :=
  H.mixing.symm.trans (weakMixing_iff_mass_ne_one hm H)

/-- `right i` marks a particle in the right chamber. The two wall
orientations are opposite, as are the two collision orientations. -/
def outward (right : ι → Bool) (m : ℝ) (i : ι × Bool) : Space ι :=
  if right i.1 = i.2 then -normal m i else normal m i

omit [Nontrivial ι] in
theorem outward_norm (right : ι → Bool) (hm : 0 < m) (i : ι × Bool) :
    ‖outward right m i‖ = 1 := by
  unfold outward
  split <;> simp [normal_norm hm]

def offset (right : ι → Bool) (ℓ : ℝ) (i : ι × Bool) : ℝ :=
  if right i.1 && !i.2 then ℓ else 0

/-- Positions in the coordinates where the piston has coordinate
`√m * q` and the gas particles have unchanged coordinates. -/
def chamber (right : ι → Bool) (m ℓ : ℝ) : Set (Space ι) :=
  {x | ∀ i, if right i then x none / Real.sqrt m ≤ x (some i) ∧ x (some i) ≤ ℓ
    else 0 ≤ x (some i) ∧ x (some i) ≤ x none / Real.sqrt m}

omit [Nontrivial ι] in
theorem chamber_eq (right : ι → Bool) (hm : 0 < m) (ℓ : ℝ) :
    chamber right m ℓ =
      {x | ∀ j, ⟪outward right m j, x⟫ ≤ offset right ℓ j} := by
  ext x
  have hs : 0 < Real.sqrt m := by positivity
  have hsp : 0 < (Real.sqrt (1 + m))⁻¹ := by positivity
  have hnp (r : ℝ) : (Real.sqrt (1 + m))⁻¹ * r ≤ 0 ↔ r ≤ 0 := by
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ (b := r) (c := 0) hsp)
  have hw (i : Option ι) : ⟪axis i, x⟫ = x i := by
    simp [axis, EuclideanSpace.inner_single_left]
  have hc (i : ι) : ⟪collision m i, x⟫ =
      (Real.sqrt (1 + m))⁻¹ * (Real.sqrt m * x (some i) - x none) := by
    rw [collision, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hw, hw]
  simp only [chamber, mem_setOf_eq, Prod.forall, Bool.forall_bool]
  apply forall_congr'
  intro i
  cases hi : right i
  · simp [outward, normal, offset, hi, inner_neg_left, hw, hc, le_div_iff₀ hs,
      mul_comm (Real.sqrt m), hnp]
  · simp [outward, normal, offset, hi, inner_neg_left, hw, hc, div_le_iff₀ hs,
      mul_comm (Real.sqrt m), mul_nonneg_iff_of_pos_left hsp, sub_nonneg, and_comm]

/-- Gas at any fixed nonzero speed. Rescaling time acts simultaneously
on both coordinates of the product flow. -/
theorem gas {right : ι → Bool} {ℓ s : ℝ} (hm : 0 < m) (hs : s ≠ 0)
    {φ : ℝ → Z (chamber right m ℓ) → Z (chamber right m ℓ)}
    (H : Criterion (outward right m) (chamber right m ℓ) φ) :
    (WeaklyMixing (phaseProbability (chamber right m ℓ)) (fun t => φ (s * t)) ↔ m ≠ 1) ∧
    (ErgodicFlow (phaseProbability (chamber right m ℓ)) (fun t => φ (s * t)) ↔ m ≠ 1) := by
  have hmix := weakMixing_iff_mass_ne_one_of_sign hm H (by
    intro i
    unfold outward
    split
    · exact Or.inr rfl
    · exact Or.inl rfl)
  exact ⟨(WeaklyMixing.rescale_iff _ φ hs).trans hmix,
    (ErgodicFlow.rescale_iff _ φ hs).trans (H.mixing.symm.trans hmix)⟩

end Piston

namespace RegularSimplex

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ι → E} {d : ℕ}

/-- Every two distinct normals are adjacent, since their inner product
is strictly negative. One such pair forces the group to be infinite. -/
theorem group_and_graph [Nontrivial ι] (hd : 3 ≤ d) (hn : ∀ i, ‖n i‖ = 1)
    (hg : ∀ i j, i ≠ j → ⟪n i, n j⟫ = -1 / (d : ℝ)) :
    Infinite (reflectionGroup n) ∧ (facetGraph n).Connected := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨Piston.infinite_of_regular_pair i j (hn i) (hn j) hd (hg i j hij),
    ⟨fun x y => ?_⟩⟩
  by_cases h : x = y
  · subst y
    exact .rfl
  have ha : (facetGraph n).Adj x y := by
    refine ⟨h, ?_⟩
    rw [hg x y h]
    exact div_ne_zero (by norm_num) (by exact_mod_cast (show d ≠ 0 by omega))
  exact ha.reachable

section Gram

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial ι] {Ω : Set E} {Φ : ℝ → Z Ω → Z Ω}

theorem weakMixing_of_gram (H : Criterion n Ω Φ) (hd : 3 ≤ d) (hn : ∀ i, ‖n i‖ = 1)
    (hg : ∀ i j, i ≠ j → ⟪n i, n j⟫ = -1 / (d : ℝ)) :
    WeaklyMixing (phaseProbability Ω) Φ :=
  H.weakMixing_iff.mpr (group_and_graph hd hn hg)

theorem ergodic_of_gram (H : Criterion n Ω Φ) (hd : 3 ≤ d) (hn : ∀ i, ‖n i‖ = 1)
    (hg : ∀ i j, i ≠ j → ⟪n i, n j⟫ = -1 / (d : ℝ)) :
    ErgodicFlow (phaseProbability Ω) Φ :=
  H.mixing.mp (weakMixing_of_gram H hd hn hg)

end Gram

/-- Coordinates for a regular simplex in the hyperplane perpendicular to
the all-ones vector. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def ones (d : ℕ) : Ambient d := WithLp.toLp 2 fun _ => 1

def plane (d : ℕ) : Submodule ℝ (Ambient d) := (ℝ ∙ ones d)ᗮ

theorem ones_inner (d : ℕ) : ⟪ones d, ones d⟫ = (d : ℝ) + 1 := by
  rw [PiLp.inner_apply]
  simp [ones]

theorem dimension (d : ℕ) : Module.finrank ℝ (plane d) = d := by
  have h : ones d ≠ 0 := by
    intro he
    have hz := ones_inner d
    rw [he, inner_zero_left] at hz
    exact (by positivity : (0 : ℝ) < d + 1).ne hz
  have he := (ℝ ∙ ones d).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton h, finrank_euclideanSpace_fin] at he
  unfold plane
  omega

def coordinate (i : Fin (d + 1)) : Ambient d := EuclideanSpace.single i 1

theorem ones_coordinate (i : Fin (d + 1)) : ⟪ones d, coordinate i⟫ = 1 := by
  simp [ones, coordinate, EuclideanSpace.inner_single_right]

theorem coordinate_inner (i j : Fin (d + 1)) :
    ⟪coordinate i, coordinate j⟫ = if i = j then 1 else 0 := by
  simp [coordinate, EuclideanSpace.inner_single_left]

/-- A positive multiple of the vector from the vertex to the barycenter. -/
def outward (i : Fin (d + 1)) : plane d :=
  ⟨ones d - ((d : ℝ) + 1) • coordinate i, by
    rw [plane, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_smul_right, ones_inner, ones_coordinate]
    ring⟩

theorem outward_inner (i j : Fin (d + 1)) :
    ⟪outward i, outward j⟫ =
      if i = j then ((d : ℝ) + 1) * d else -((d : ℝ) + 1) := by
  rw [Submodule.coe_inner]
  change ⟪ones d - ((d : ℝ) + 1) • coordinate i,
    ones d - ((d : ℝ) + 1) • coordinate j⟫ = _
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, ones_inner, ones_coordinate,
    real_inner_comm (ones d) (coordinate i), ones_coordinate, coordinate_inner]
  split <;> ring

/-- Normalize the centered coordinate vectors with the outward sign. -/
def normal (i : Fin (d + 1)) : plane d :=
  (Real.sqrt (((d : ℝ) + 1) * d))⁻¹ • outward i

theorem normal_inner (hd : 0 < d) (i j : Fin (d + 1)) :
    ⟪normal i, normal j⟫ = if i = j then 1 else -1 / (d : ℝ) := by
  have h : 0 < (((d : ℝ) + 1) * d) := by positivity
  unfold normal
  erw [real_inner_smul_left (outward i), real_inner_smul_right (outward i) (outward j)]
  rw [← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt h.le, outward_inner]
  split <;> field_simp

theorem normal_norm (hd : 0 < d) (i : Fin (d + 1)) : ‖normal i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, normal_inner hd, if_pos rfl, Real.sqrt_one]

theorem normal_group_and_graph (hd : 3 ≤ d) :
    Infinite (reflectionGroup (normal (d := d))) ∧
      (facetGraph (normal (d := d))).Connected := by
  letI : Nontrivial (Fin (d + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hd' : 0 < d := by omega
  exact group_and_graph hd (normal_norm hd') fun i j h =>
    (normal_inner hd' i j).trans (if_neg h)

variable {Ω : Set (plane d)} {Φ : ℝ → Z Ω → Z Ω}

/-- For the explicit simplex normals the dimension is the sole remaining
numerical hypothesis. -/
theorem weakMixing (hd : 3 ≤ d) (H : Criterion normal Ω Φ) :
    WeaklyMixing (phaseProbability Ω) Φ :=
  H.weakMixing_iff.mpr (normal_group_and_graph hd)

theorem ergodic (hd : 3 ≤ d) (H : Criterion normal Ω Φ) :
    ErgodicFlow (phaseProbability Ω) Φ :=
  H.mixing.mp (weakMixing hd H)

end RegularSimplex

end Billiards
