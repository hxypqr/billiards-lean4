import Billiards.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped RealInnerProductSpace

/-!
# Wall and piston collision geometry

For an arbitrary finite particle set the piston is coordinate `none`, in
mass-scaled coordinates. Normals are chosen up to sign. We separate
geometry and the numerical implication of the finite-angle test from
the dynamical identification with billiard flow.
-/

namespace Billiards.Piston

open Billiards.Reflection

noncomputable section

/-- The four positive nontrivial cosines in the finite test. -/
def admissible (x : ℝ) : Prop :=
  x = 1 / 2 ∨ x = Real.sqrt 2 / 2 ∨ x = (Real.sqrt 5 - 1) / 4 ∨ x = (Real.sqrt 5 + 1) / 4

theorem unique_intersection {c s : ℝ} (hc : admissible c) (hs : admissible s)
    (he : c + s ^ 2 = 1) : c = 1 / 2 := by
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₅ : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have l₂ : 14 / 10 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have u₂ : Real.sqrt 2 < 15 / 10 := by nlinarith
  have l₅ : 22 / 10 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have u₅ : Real.sqrt 5 < 23 / 10 := by nlinarith
  rcases hc with h | h | h | h
  · exact h
  all_goals rcases hs with hs | hs | hs | hs <;> rw [h, hs] at he <;>
    linarith only [h₂, h₅, l₂, u₂, l₅, u₅, he]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type*) := EuclideanSpace ℝ (Option ι)

def axis (i : Option ι) : Space ι := EuclideanSpace.single i 1

def collision (m : ℝ) (i : ι) : Space ι :=
  (Real.sqrt (1 + m))⁻¹ • (Real.sqrt m • axis (some i) - axis none)

def normal (m : ℝ) (i : ι × Bool) : Space ι :=
  if i.2 then collision m i.1 else axis (some i.1)

variable {m : ℝ}

theorem axis_inner (i j : Option ι) :
    ⟪axis i, axis j⟫ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem axis_norm (i : Option ι) : ‖axis i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, axis_inner, if_pos rfl, Real.sqrt_one]

theorem collision_inner (hm : 0 < m) (i j : ι) :
    ⟪collision m i, collision m j⟫ = if i = j then 1 else 1 / (1 + m) := by
  have hs : 0 < Real.sqrt (1 + m) := by positivity
  have hsq : Real.sqrt (1 + m) ^ 2 = 1 + m := Real.sq_sqrt (by positivity)
  simp only [collision, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, axis_inner]
  by_cases h : i = j
  · simp [h]
    field_simp
    nlinarith [Real.sq_sqrt hm.le]
  · simp [h]
    field_simp
    nlinarith

theorem collision_norm (hm : 0 < m) (i : ι) : ‖collision m i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, collision_inner hm, if_pos rfl, Real.sqrt_one]

theorem normal_norm (hm : 0 < m) (i : ι × Bool) : ‖normal m i‖ = 1 := by
  unfold normal
  split
  · exact collision_norm hm _
  · exact axis_norm _

theorem wall_collision (m : ℝ) (i : ι) :
    ⟪axis (some i), collision m i⟫ = Real.sqrt m / Real.sqrt (1 + m) := by
  simp [collision, real_inner_smul_right, inner_sub_right, axis_inner, axis_norm, div_eq_inv_mul]

theorem normal_graph_connected [Nonempty ι] (hm : 0 < m) :
    (facetGraph (normal (ι := ι) m)).Connected := by
  have hw (i : ι) : (facetGraph (normal m)).Adj (i, false) (i, true) := by
    refine ⟨by simp, ?_⟩
    change ⟪axis (some i), collision m i⟫ ≠ 0
    rw [wall_collision]
    positivity
  have hc (i j : ι) : (facetGraph (normal m)).Reachable (i, true) (j, true) := by
    by_cases h : i = j
    · subst j
      exact .rfl
    have ha : (facetGraph (normal m)).Adj (i, true) (j, true) := by
      refine ⟨by simp [h], ?_⟩
      change ⟪collision m i, collision m j⟫ ≠ 0
      rw [collision_inner hm, if_neg h]
      positivity
    exact ha.reachable
  have hw' (i : ι × Bool) : (facetGraph (normal m)).Reachable i (i.1, true) := by
    rcases i with ⟨j, _ | _⟩
    · exact (hw j).reachable
    · exact .rfl
  exact ⟨fun i j => (hw' i).trans ((hc i.1 j.1).trans (hw' j).symm)⟩

/-- For at least two particles, the two actual Gram entries in the finite test
already force mass one. -/
theorem mass_one_of_angles [Nontrivial ι] (hm : 0 < m)
    (h : ∀ i j : ι × Bool, i ≠ j → 0 < ⟪normal m i, normal m j⟫ → ⟪normal m i, normal m j⟫ < 1 →
      admissible ⟪normal m i, normal m j⟫) : m = 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hc : admissible (1 / (1 + m)) := by
    have he := collision_inner hm i j
    rw [if_neg hij] at he
    rw [← he]
    apply h (i, true) (j, true) (by simp [hij])
    · change 0 < ⟪collision m i, collision m j⟫
      rw [collision_inner hm, if_neg hij]
      positivity
    · change ⟪collision m i, collision m j⟫ < 1
      rw [collision_inner hm, if_neg hij, div_lt_one (by positivity)]
      linarith
  have hs : admissible (Real.sqrt m / Real.sqrt (1 + m)) := by
    rw [← wall_collision m i]
    apply h (i, false) (i, true) (by simp)
    · change 0 < ⟪axis (some i), collision m i⟫
      rw [wall_collision]
      positivity
    · change ⟪axis (some i), collision m i⟫ < 1
      rw [wall_collision, div_lt_one (by positivity)]
      exact Real.sqrt_lt_sqrt hm.le (by linarith)
  have he := unique_intersection hc hs (by
    rw [div_pow, Real.sq_sqrt hm.le, Real.sq_sqrt (by positivity : 0 ≤ 1 + m)]
    field_simp)
  field_simp at he
  linarith

/-- In mass-scaled coordinates, the normal component reverses at each collision. -/
theorem collision_action (hm : 0 < m) (i : ι) (x : Space ι) :
    mirror (collision m i) x = x -
      ((2 * (Real.sqrt m * ⟪axis (some i), x⟫ - ⟪axis none, x⟫)) / (1 + m)) •
      (Real.sqrt m • axis (some i) - axis none) := by
  rw [mirror_apply _ _ (collision_norm hm i)]
  unfold collision
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, smul_smul]
  congr 2
  have hs : 0 < Real.sqrt (1 + m) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + m)]

theorem collision_one_axis (i : ι) (k : Option ι) :
    mirror (collision 1 i) (axis k) = axis (Equiv.swap (some i) none k) := by
  rw [collision_action (by norm_num), Real.sqrt_one, one_smul, axis_inner, axis_inner]
  by_cases h : k = some i
  · subst k
    simp
    norm_num
  by_cases hk : k = none
  · subst k
    simp
    norm_num
  rw [Equiv.swap_apply_of_ne_of_ne h hk, if_neg (Ne.symm h), if_neg (Ne.symm hk)]
  simp

theorem wall_axis (i : ι) (k : Option ι) :
    mirror (axis (some i)) (axis k) = if some i = k then -axis k else axis k := by
  rw [mirror_apply _ _ (axis_norm _), axis_inner]
  split
  · subst k
    simp [two_smul]
  · simp

theorem normal_span [Nonempty ι] (hm : 0 < m) :
    Submodule.span ℝ (Set.range (normal (ι := ι) m)) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (normal (ι := ι) m))
  have hw (i : ι) : axis (some i) ∈ W := Submodule.subset_span ⟨(i, false), rfl⟩
  have ha (k : Option ι) : axis k ∈ W := by
    cases k with
    | some i => exact hw i
    | none =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hc : collision m i ∈ W := Submodule.subset_span ⟨(i, true), rfl⟩
      have h := W.smul_mem (Real.sqrt (1 + m)) hc
      rw [collision, smul_inv_smul₀ (by positivity)] at h
      simpa using W.sub_mem (W.smul_mem (Real.sqrt m) (hw i)) h
  have hb := (EuclideanSpace.basisFun (Option ι) ℝ).toBasis.span_eq
  apply top_unique
  rw [← hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  simpa [axis] using ha i

/-- Signed coordinate axes form a finite faithful test set for the equal-mass group. -/
def signedAxes (ι : Type*) [DecidableEq ι] : Set (Space ι) :=
  Set.range (axis (ι := ι)) ∪ Set.range (fun k : Option ι => -axis k)

theorem equal_mass_generator (i : ι × Bool) :
    Set.MapsTo (mirror (normal 1 i)) (signedAxes ι) (signedAxes ι) := by
  have he (k : Option ι) : mirror (normal 1 i) (axis k) ∈ signedAxes ι := by
    rcases i with ⟨i, _ | _⟩
    · change mirror (axis (some i)) (axis k) ∈ signedAxes ι
      rw [wall_axis]
      split
      · exact Or.inr ⟨k, rfl⟩
      · exact Or.inl ⟨k, rfl⟩
    · change mirror (collision 1 i) (axis k) ∈ signedAxes ι
      rw [collision_one_axis]
      exact Or.inl ⟨_, rfl⟩
  rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact he k
  · change mirror (normal 1 i) (-axis k) ∈ signedAxes ι
    rw [map_neg]
    rcases he k with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]
      exact Or.inr ⟨j, rfl⟩
    · rw [← hj, neg_neg]
      exact Or.inl ⟨j, rfl⟩

theorem equal_mass_group_action {g : Space ι ≃ₗᵢ[ℝ] Space ι}
    (hg : g ∈ reflectionGroup (normal 1)) : Set.MapsTo g (signedAxes ι) (signedAxes ι) := by
  suffices Set.MapsTo g (signedAxes ι) (signedAxes ι) ∧
      Set.MapsTo (g⁻¹ : Space ι ≃ₗᵢ[ℝ] Space ι) (signedAxes ι) (signedAxes ι) from this.1
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    have hi : (mirror (normal 1 i))⁻¹ = mirror (normal 1 i) := Submodule.reflection_inv
    exact ⟨equal_mass_generator i, by rw [hi]; exact equal_mass_generator i⟩
  | one => exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  | mul g f _ _ hg hf =>
    rw [mul_inv_rev]
    exact ⟨fun _ hx => hg.1 (hf.1 hx), fun _ hx => hf.2 (hg.2 hx)⟩
  | inv g _ hg => rw [inv_inv]; exact hg.symm

theorem equal_mass_finite : Finite (reflectionGroup (normal (ι := ι) 1)) := by
  have hfin : (signedAxes ι).Finite := (Set.finite_range _).union (Set.finite_range _)
  letI : Finite (signedAxes ι) := hfin
  let f : reflectionGroup (normal (ι := ι) 1) → Option ι → signedAxes ι :=
    fun g k => ⟨g.val (axis k), equal_mass_group_action g.property (Or.inl ⟨k, rfl⟩)⟩
  apply Finite.of_injective f
  intro g h hgh
  have he : g.val.toLinearMap = h.val.toLinearMap := by
    apply (EuclideanSpace.basisFun (Option ι) ℝ).toBasis.ext
    intro i
    have hi : g.val (axis i) = h.val (axis i) := congrArg Subtype.val (congrFun hgh i)
    simpa [axis] using hi
  apply Subtype.ext
  ext v i
  exact congrArg (fun x : Space ι => x i) (LinearMap.congr_fun he v)

section FiniteTest

variable {E J K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The entire family of reflected normals, not just the original facet normals. -/
def roots (n : J → E) : Set E :=
  Set.range (fun p : reflectionGroup n × J => p.1.val (n p.2))

/-- The converse of the finite-angle test with an arbitrary finite alphabet.
The selected normals need only span, and their number bounds the exponent. -/
theorem finite_of_gram_alphabet [Finite K] {n : J → E} {s : K → J}
    (hspan : Submodule.span ℝ (Set.range (n ∘ s)) = ⊤)
    {C : Set ℝ} (hC : C.Finite)
    (ht : ∀ x ∈ roots n, ∀ k, ⟪x, n (s k)⟫ ∈ C) :
    Finite (reflectionGroup n) ∧ (roots n).Finite ∧
      (roots n).ncard ≤ C.ncard ^ Nat.card K := by
  letI : Finite C := hC.to_subtype
  let code : roots n → K → C := fun x k => ⟨⟪x.val, n (s k)⟫, ht _ x.property k⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    have hv := (Submodule.eq_top_iff'.mp hspan) v
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact congrArg Subtype.val (congrFun hxy k)
    | zero => simp
    | add v w _ _ hv hw => rw [inner_add_right, inner_add_right, hv, hw]
    | smul c v _ hv => rw [real_inner_smul_right, real_inner_smul_right, hv]
  letI : Finite (roots n) := Finite.of_injective code hinj
  refine ⟨?_, Set.finite_coe_iff.mp inferInstance, ?_⟩
  · let act : reflectionGroup n → K → roots n :=
      fun g k => ⟨g.val (n (s k)), ⟨(g, s k), rfl⟩⟩
    apply Finite.of_injective act
    intro g f h
    have he : g.val.toLinearMap = f.val.toLinearMap := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨k, rfl⟩
      exact congrArg Subtype.val (congrFun h k)
    exact Subtype.ext (LinearIsometryEquiv.ext (LinearMap.congr_fun he))
  · have hb := Nat.card_le_card_of_injective code hinj
    rwa [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hb

def cosines : Set ℝ :=
  {0, 1, -1, 1 / 2, -(1 / 2), Real.sqrt 2 / 2, -(Real.sqrt 2 / 2),
   (Real.sqrt 5 - 1) / 4, -((Real.sqrt 5 - 1) / 4),
   (Real.sqrt 5 + 1) / 4, -((Real.sqrt 5 + 1) / 4)}

theorem cosines_card : cosines.ncard ≤ 11 := by
  unfold cosines
  have aux {s : Set ℝ} {n : ℕ} (x : ℝ) (h : s.ncard ≤ n) :
      (insert x s).ncard ≤ n + 1 := (Set.ncard_insert_le x s).trans (Nat.succ_le_succ h)
  apply aux; apply aux; apply aux; apply aux; apply aux
  apply aux; apply aux; apply aux; apply aux; apply aux
  simp

theorem finite_test [Finite K] {n : J → E} {s : K → J}
    (hspan : Submodule.span ℝ (Set.range (n ∘ s)) = ⊤)
    (ht : ∀ x ∈ roots n, ∀ k, ⟪x, n (s k)⟫ ∈ cosines) :
    Finite (reflectionGroup n) ∧ (roots n).Finite ∧
      (roots n).ncard ≤ 11 ^ Nat.card K := by
  obtain ⟨hg, hr, hc⟩ := finite_of_gram_alphabet hspan (by simp [cosines]) ht
  exact ⟨hg, hr, hc.trans (Nat.pow_le_pow_left cosines_card _)⟩

end FiniteTest

theorem admissible_of_cosines {x : ℝ} (hx : x ∈ cosines) (h0 : 0 < x) (h1 : x < 1) :
    admissible x := by
  have h₅ : 1 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  simp only [cosines, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h
  · linarith
  · linarith
  · linarith
  · exact Or.inl h
  · linarith
  · exact Or.inr (Or.inl h)
  · linarith [Real.sqrt_nonneg 2]
  · exact Or.inr (Or.inr (Or.inl h))
  · linarith
  · exact Or.inr (Or.inr (Or.inr h))
  · linarith

/-- The exact obstruction in the piston problem, using the eleven-number set
from the polytope paper. Testing just the original pairs suffices in this family. -/
theorem mass_one_of_cosines [Nontrivial ι] (hm : 0 < m)
    (h : ∀ i j : ι × Bool, ⟪normal m i, normal m j⟫ ∈ cosines) : m = 1 :=
  mass_one_of_angles (ι := ι) hm fun i j _ => admissible_of_cosines (h i j)

/-! ## A direct arithmetic proof of the group criterion

The product of two mirrors has a complex eigenvalue of the form z²,
where z + 1/z is twice their inner product. Finiteness therefore gives
two roots of unity for a pair of distinct collisions and for a wall
paired with its collision. For the latter root, the eighth power
is congruent to one modulo four in the ring of algebraic integers.
The binomial expansion rules out nontrivial torsion of this form.
-/

private theorem no_half {b : ℂ} (hb : IsIntegral ℤ b) (he : 2 * b = 1) : False := by
  obtain ⟨k, hk⟩ := hb.exists_int_iff_exists_rat.mp
    ⟨1 / 2, by push_cast; linear_combination he / 2⟩
  rw [hk] at he
  have hi : 2 * k = 1 := by exact_mod_cast he
  omega

private theorem pow_mod_four {b : ℂ} (hb : IsIntegral ℤ b) (n : ℕ) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (1 + 4 * b) ^ n = 1 + 4 * b * (n + 4 * c) := by
  induction n with
  | zero => exact ⟨0, isIntegral_zero, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ih
    have h4 : IsIntegral ℤ (4 : ℂ) := by simpa using (isIntegral_natCast (B := ℂ) 4)
    refine ⟨c + b * (n + 4 * c), hc.add (hb.mul ((isIntegral_natCast _).add (h4.mul hc))), ?_⟩
    rw [pow_succ, he]
    push_cast
    ring

private theorem torsion_mod_four {b : ℂ} (hb : IsIntegral ℤ b) (n : ℕ)
    (hn : 0 < n) (hp : (1 + 4 * b) ^ n = 1) : b = 0 := by
  have h2 : IsIntegral ℤ (2 : ℂ) := by simpa using (isIntegral_natCast (B := ℂ) 2)
  have h4 : IsIntegral ℤ (4 : ℂ) := by simpa using (isIntegral_natCast (B := ℂ) 4)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, mul_comm 2 k, pow_mul, sq_eq_one_iff] at hp
      rcases hp with h | h
      · exact ih k (by omega) (by omega) h
      obtain ⟨c, hc, he⟩ := pow_mod_four hb k
      rw [he] at h
      exact (no_half (hb.mul ((isIntegral_natCast k).add (h4.mul hc))).neg
        (by linear_combination -h / 2)).elim
    · obtain ⟨c, hc, he⟩ := pow_mod_four hb (2 * k + 1)
      rw [he, add_eq_left] at hp
      rcases mul_eq_zero.mp hp with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      push_cast at h
      exact (no_half ((isIntegral_natCast k).add (h2.mul hc)).neg
        (by linear_combination -h)).elim

private theorem pair_torsion {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : J → E} [Finite (reflectionGroup n)] (i j : J)
    (hi : ‖n i‖ = 1) (hj : ‖n j‖ = 1) (t : ℝ)
    (ht : ⟪n i, n j⟫ = t) (h0 : -1 < t) (h1 : t < 1) :
    ∃ z : ℂ, z ^ 2 - 2 * (t : ℂ) * z + 1 = 0 ∧ ∃ k : ℕ, 0 < k ∧ z ^ k = 1 := by
  let u := Real.sqrt (1 - t ^ 2)
  have hu : (u : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith)
  let z : ℂ := t + u * Complex.I
  have hz : z ^ 2 - 2 * (t : ℂ) * z + 1 = 0 := by
    dsimp [z]
    linear_combination (u : ℂ) ^ 2 * Complex.I_sq - hu
  let f : E → ℂ := fun x => (⟪n i, x⟫ : ℝ) - z * (⟪n j, x⟫ : ℝ)
  have hii : ⟪n i, n i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hi]; norm_num
  have hjj : ⟪n j, n j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hj]; norm_num
  have hji : ⟪n j, n i⟫ = t := (real_inner_comm _ _).trans ht
  have hne : f (n j) ≠ 0 := by
    simp only [f, ht, hjj, Complex.ofReal_one, mul_one, sub_ne_zero]
    intro he
    rw [← he] at hz
    have hreal : t ^ 2 - 2 * t * t + 1 = 0 := by exact_mod_cast hz
    nlinarith
  let g : reflectionGroup n := ⟨mirror (n i) * mirror (n j),
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) (Subgroup.subset_closure ⟨j, rfl⟩)⟩
  have hf (x : E) : f (g.val x) = z ^ 2 * f x := by
    change f (mirror (n i) (mirror (n j) x)) = _
    rw [mirror_apply _ _ hi, mirror_apply _ _ hj]
    simp only [f, inner_sub_right, real_inner_smul_right, hii, hjj, ht, hji]
    push_cast
    linear_combination (- (⟪n i, x⟫ : ℝ) + (z + 2 * t) * (⟪n j, x⟫ : ℝ)) * hz
  have hf' (r : ℕ) : f ((g ^ r).val (n j)) = (z ^ 2) ^ r * f (n j) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact (hf ((g ^ r).val (n j))).trans (congrArg (fun a => z ^ 2 * a) ih)
  obtain ⟨k, hk, hp⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  refine ⟨z, hz, 2 * k, by omega, ?_⟩
  apply mul_right_cancel₀ hne
  rw [one_mul, pow_mul, ← hf', hp]
  rfl

private theorem pair_integral {c : ℝ} {z : ℂ} (he : z ^ 2 - 2 * (c : ℂ) * z + 1 = 0)
    {k : ℕ} (hk : 0 < k) (hp : z ^ k = 1) : IsIntegral ℤ (2 * (c : ℂ)) := by
  have hz : IsIntegral ℤ z := .of_pow hk (by rw [hp]; exact isIntegral_one)
  have hi : IsIntegral ℤ z⁻¹ := .of_pow hk (by rw [inv_pow, hp, inv_one]; exact isIntegral_one)
  have hn : z ≠ 0 := by intro h; rw [h, zero_pow hk.ne'] at hp; exact zero_ne_one hp
  have he' : 2 * (c : ℂ) = z + z⁻¹ := by
    apply mul_right_cancel₀ hn
    rw [add_mul, inv_mul_cancel₀ hn]
    linear_combination -he
  rw [he']
  exact hz.add hi

private theorem two_angles {c s : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (ht : c + s ^ 2 = 1) (hc : IsIntegral ℤ (2 * (c : ℂ)))
    {z : ℂ} (he : z ^ 2 - 2 * (s : ℂ) * z + 1 = 0)
    {k : ℕ} (hk : 0 < k) (hp : z ^ k = 1) : c = 1 / 2 := by
  have hz : IsIntegral ℤ z := .of_pow hk (by rw [hp]; exact isIntegral_one)
  have ht' : (c : ℂ) + (s : ℂ) ^ 2 = 1 := by exact_mod_cast ht
  let a : ℂ := (1 - 2 * c) * z ^ 2
  have ha : IsIntegral ℤ a := (isIntegral_one.sub hc).mul (hz.pow 2)
  have he' : z ^ 4 = 2 * a - 1 := by
    dsimp [a]
    linear_combination (z ^ 2 + 2 * s * z + 1) * he + 4 * z ^ 2 * ht'
  have h8 : z ^ 8 = 1 + 4 * (a * (a - 1)) := by
    rw [show 8 = 4 * 2 by decide, pow_mul, he']
    ring
  have hzero := torsion_mod_four (ha.mul (ha.sub isIntegral_one)) k hk (by
    rw [← h8, ← pow_mul, mul_comm 8 k, pow_mul, hp, one_pow])
  rcases mul_eq_zero.mp hzero with h | h
  · have hn : z ≠ 0 := by intro e; rw [e, zero_pow hk.ne'] at hp; exact zero_ne_one hp
    have hx : 1 - 2 * (c : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hn)
    have hy : 1 - 2 * c = 0 := by exact_mod_cast hx
    linarith
  · have ha1 := sub_eq_zero.mp h
    rw [ha1] at he'
    norm_num at he'
    have hs := congrArg (fun w : ℂ => w ^ 2) ha1
    change ((1 - 2 * (c : ℂ)) * z ^ 2) ^ 2 = 1 ^ 2 at hs
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by decide, he', mul_one, one_pow] at hs
    have hreal : (1 - 2 * c) ^ 2 = 1 := by exact_mod_cast hs
    nlinarith

/-- Exact group classification for the piston. No classification of finite
reflection groups or finite-angle restriction is used here. -/
theorem finite_iff_mass_one [Nontrivial ι] (hm : 0 < m) :
    Finite (reflectionGroup (normal (ι := ι) m)) ↔ m = 1 := by
  constructor
  · intro hf
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have h0 : 0 < 1 / (1 + m) := by positivity
    have h1 : 1 / (1 + m) < 1 := by rw [div_lt_one (by positivity)]; linarith
    obtain ⟨w, hw, k, hk, hpk⟩ := pair_torsion (n := normal m) (i, true) (j, true)
      (normal_norm hm _) (normal_norm hm _) _ ((collision_inner hm i j).trans (if_neg hij)) (by linarith) h1
    obtain ⟨z, hz, l, hl, hpl⟩ := pair_torsion (n := normal m) (i, false) (i, true)
      (normal_norm hm _) (normal_norm hm _) _ (wall_collision m i) (by linarith [show 0 < Real.sqrt m / Real.sqrt (1 + m) by positivity])
      (by rw [div_lt_one (by positivity)]; exact Real.sqrt_lt_sqrt hm.le (by linarith))
    have he := two_angles h0 h1 (by
      rw [div_pow, Real.sq_sqrt hm.le, Real.sq_sqrt (by positivity : 0 ≤ 1 + m)]
      field_simp) (pair_integral hw hk hpk) hz hl hpl
    field_simp at he
    linarith
  · rintro rfl
    exact equal_mass_finite

/-- In particular, the Gram entry of two distinct regular simplex normals
forces the group to be infinite in all dimensions at least three. -/
theorem infinite_of_regular_pair {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : J → E} (i j : J) (hi : ‖n i‖ = 1) (hj : ‖n j‖ = 1)
    {d : ℕ} (hd : 3 ≤ d) (ht : ⟪n i, n j⟫ = -1 / (d : ℝ)) :
    Infinite (reflectionGroup n) := by
  constructor
  intro hf
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨z, he, k, hk, hp⟩ := pair_torsion i j hi hj _ ht
    ((lt_div_iff₀ (by linarith : 0 < (d : ℝ))).mpr (by linarith))
    ((div_lt_iff₀ (by linarith : 0 < (d : ℝ))).mpr (by linarith))
  obtain ⟨b, hb⟩ := (pair_integral he hk hp).exists_int_iff_exists_rat.mp
    ⟨2 * (-1 / d : ℚ), by push_cast; rfl⟩
  have hb' : 2 * (-1 / (d : ℝ)) = b := by exact_mod_cast hb
  have hlow : -1 < (b : ℝ) := by
    rw [← hb', ← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < (d : ℝ))]
    linarith
  have hupp : (b : ℝ) < 0 := by
    rw [← hb', ← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < (d : ℝ))]
    linarith
  have hl : (-1 : ℤ) < b := by exact_mod_cast hlow
  have hu : b < 0 := by exact_mod_cast hupp
  omega

end

end Billiards.Piston

