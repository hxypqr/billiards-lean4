import Billiards.Bilinear
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Flat chart graph identities

The base space is an arbitrary finite-dimensional real normed space with
a Haar measure. We differentiate complex test functions in two constant
directions. Integration by parts and symmetry of the second Fréchet
derivative yield the mixed identity on the smooth core. The identities
then pass to the closure of the graph in three copies of L².
-/

open MeasureTheory
open scoped InnerProductSpace ContDiff

noncomputable section
namespace Billiards.Graph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A chart test function with support compactly contained in the regular
chart, viewed after extension by zero in the surrounding vector space. -/
structure Test (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  val : V → ℂ
  smooth : ContDiff ℝ ∞ val
  support : HasCompactSupport val

namespace Test

variable (f g : Test V)

theorem smooth_deriv : ContDiff ℝ ∞ (fderiv ℝ f.val) :=
  f.smooth.fderiv_right (by simp)

/-- Constant-direction differentiation preserves the smooth core. -/
def D (v : V) : Test V where
  val x := fderiv ℝ f.val x v
  smooth := f.smooth_deriv.clm_apply contDiff_const
  support := (f.support.fderiv ℝ).comp_left (g := fun L : V →L[ℝ] ℂ => L v) rfl

theorem commute (v w : V) : (f.D v).D w = (f.D w).D v := by
  have he : ((f.D v).D w).val = ((f.D w).D v).val := by
    funext x
    have hd := f.smooth_deriv.differentiable (by simp) x
    have hs := f.smooth.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
    change (fderiv ℝ (fun y => fderiv ℝ f.val y v) x) w =
      (fderiv ℝ (fun y => fderiv ℝ f.val y w) x) v
    rw [fderiv_clm_apply hd (differentiableAt_const v),
      fderiv_clm_apply hd (differentiableAt_const w)]
    simpa using hs.eq w v
  exact (by cases h : (f.D v).D w; cases k : (f.D w).D v; rw [h, k] at he; cases he; rfl)

variable [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

theorem square_integrable : MemLp f.val 2 μ :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.support

def L : Lp ℂ 2 μ := (f.square_integrable μ).toLp f.val

private def B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).flip.comp Complex.conjCLE.toContinuousLinearMap

private theorem integrable_B : Integrable (fun x => B (f.val x) (g.val x)) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (B.continuous.comp f.smooth.continuous).clm_apply g.smooth.continuous
  · change HasCompactSupport (g.val * (fun x => (starRingEnd ℂ) (f.val x)))
    exact g.support.mul_right

private theorem pairing : ⟪f.L μ, g.L μ⟫_ℂ = ∫ x, B (f.val x) (g.val x) ∂μ := by
  rw [L, L, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(f.square_integrable μ).coeFn_toLp, (g.square_integrable μ).coeFn_toLp]
    with x hx hy
  rw [hx, hy, RCLike.inner_apply]
  rfl

variable [FiniteDimensional ℝ V]

/-- Integration by parts for each direction, as an L² pairing. -/
theorem by_parts (v : V) :
    ⟪f.L μ, (g.D v).L μ⟫_ℂ = -⟪(f.D v).L μ, g.L μ⟫_ℂ := by
  rw [pairing, pairing]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) (v := v) (f := f.val) (g := g.val)
    ((f.D v).integrable_B g μ) (f.integrable_B (g.D v) μ) (f.integrable_B g μ)
    (fun x _ => f.smooth.differentiable (by simp) x)
    (fun x _ => g.smooth.differentiable (by simp) x)

/-- The mixed gradient terms agree before taking the graph closure. -/
theorem mixed (v w : V) :
    ⟪(f.D v).L μ, (g.D w).L μ⟫_ℂ = ⟪(f.D w).L μ, (g.D v).L μ⟫_ℂ := by
  rw [by_parts, by_parts, f.commute v w]

end Test

/-- A graph point records the function, X derivative and Y derivative. -/
abbrev Jet (F : Type*) := F × F × F

section Algebra

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def P (a : Jet F) : F := (2 : ℂ)⁻¹ • (a.2.1 - Complex.I • a.2.2)

def Q (a : Jet F) : F := (2 : ℂ)⁻¹ • (a.2.1 + Complex.I • a.2.2)

/-- Relations in the real directional derivatives. -/
structure Relations (a b : Jet F) : Prop where
  first : ⟪a.1, b.2.1⟫_ℂ = -⟪a.2.1, b.1⟫_ℂ
  second : ⟪a.1, b.2.2⟫_ℂ = -⟪a.2.2, b.1⟫_ℂ
  mixed : ⟪a.2.1, b.2.2⟫_ℂ = ⟪a.2.2, b.2.1⟫_ℂ

namespace Relations

variable {a b : Jet F}

theorem adjP (h : Relations a b) : ⟪a.1, Q b⟫_ℂ = -⟪P a, b.1⟫_ℂ := by
  simp only [P, Q, inner_smul_left, inner_smul_right, inner_add_right, inner_sub_left,
    map_inv₀, map_ofNat, Complex.conj_I, h.first, h.second]
  ring

theorem adjQ (h : Relations a b) : ⟪Q a, b.1⟫_ℂ = -⟪a.1, P b⟫_ℂ := by
  simp only [P, Q, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
    map_inv₀, map_ofNat, Complex.conj_I, h.first, h.second]
  ring

theorem equal (h : Relations a b) : ⟪Q a, Q b⟫_ℂ = ⟪P a, P b⟫_ℂ := by
  simp only [P, Q, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, map_inv₀, map_ofNat, Complex.conj_I, h.mixed]
  ring

theorem energy (h : Relations a b) :
    4 * ⟪P a, P b⟫_ℂ = ⟪a.2.1, b.2.1⟫_ℂ + ⟪a.2.2, b.2.2⟫_ℂ := by
  simp only [P, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    map_inv₀, map_ofNat, Complex.conj_I, h.mixed]
  ring_nf
  rw [Complex.I_sq]
  ring

end Relations
end Algebra

section Closure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The graph relations extend simultaneously in the two inputs. -/
theorem extend {S : Set (Jet F)} (hs : ∀ a ∈ S, ∀ b ∈ S, Relations a b)
    (a b : ↥(closure S)) : Relations a.val b.val := by
  have hclosed : IsClosed {p : Jet F × Jet F | Relations p.1 p.2} := by
    have he :
        {p : Jet F × Jet F | Relations p.1 p.2} =
        {p | ⟪p.1.1, p.2.2.1⟫_ℂ = -⟪p.1.2.1, p.2.1⟫_ℂ} ∩
        {p | ⟪p.1.1, p.2.2.2⟫_ℂ = -⟪p.1.2.2, p.2.1⟫_ℂ} ∩
        {p | ⟪p.1.2.1, p.2.2.2⟫_ℂ = ⟪p.1.2.2, p.2.2.1⟫_ℂ} := by
      ext p
      exact ⟨fun h => ⟨⟨h.first, h.second⟩, h.mixed⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [he]
    exact ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have hsub : S ×ˢ S ⊆ {p : Jet F × Jet F | Relations p.1 p.2} :=
    fun p hp => hs p.1 hp.1 p.2 hp.2
  have hm : (a.val, b.val) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨a.property, b.property⟩
  exact closure_minimal hsub hclosed hm

/-- Form a Fourier data record using the raising and lowering combinations
of the two derivatives. No Fourier convergence is needed for this step. -/
def modes (s : ℤ → Jet F) : Bilinear.ModeData F where
  u j := (s j).1
  P j := P (s j)
  Q j := Q (s j)

theorem compatible_of_relations {s t : ℤ → Jet F}
    (h : ∀ i j, Relations (s i) (t j)) :
    Bilinear.Compatible (modes s) (modes t) where
  equal j := (h j j).equal
  adjP j := (h j (j + 1)).adjP
  adjQ j := (h (j + 1) j).adjQ

end Closure

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (v w : V)

/-- The graph of the test functions with their two directional derivatives. -/
def core : Set (Jet (Lp ℂ 2 μ)) :=
  Set.range fun f : Test V => (f.L μ, (f.D v).L μ, (f.D w).L μ)

/-- Closure is in the product of three L² spaces. -/
abbrev Domain := ↥(closure (core μ v w))

variable [FiniteDimensional ℝ V]

theorem graph_relations (a b : Domain μ v w) : Relations a.val b.val := by
  refine extend (S := core μ v w) ?_ a b
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f.by_parts g μ v, f.by_parts g μ w, f.mixed g μ v w⟩

/-- Smooth compactly supported tests separate L² vectors. -/
theorem tests_dense : DenseRange (fun f : Test V => f.L μ) := by
  refine (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := μ)
    (p := 2) (by simp)).mono ?_
  rintro u ⟨g, hg, hcomp, hsmooth⟩
  let f : Test V := ⟨g, hsmooth, hcomp⟩
  refine ⟨f, Lp.ext ?_⟩
  exact (f.square_integrable μ).coeFn_toLp.trans hg.symm

private theorem eq_of_test {a b : Lp ℂ 2 μ}
    (h : ∀ f : Test V, ⟪f.L μ, a⟫_ℂ = ⟪f.L μ, b⟫_ℂ) : a = b := by
  apply ext_inner_left ℂ
  intro z
  exact (tests_dense μ).induction_on
    (p := fun t => ⟪t, a⟫_ℂ = ⟪t, b⟫_ℂ) z (isClosed_eq (by fun_prop) (by fun_prop)) h

/-- The graph closure is single-valued. Testing against smooth functions
identifies both limiting derivatives without any choice of representative. -/
theorem first_injective : Function.Injective (fun a : Domain μ v w => a.val.1) := by
  intro a b he
  change a.val.1 = b.val.1 at he
  have hm (f : Test V) : (f.L μ, (f.D v).L μ, (f.D w).L μ) ∈ closure (core μ v w) :=
    subset_closure ⟨f, rfl⟩
  refine Subtype.ext (Prod.ext he (Prod.ext (eq_of_test μ ?_) (eq_of_test μ ?_)))
  · intro f
    have ha := (graph_relations μ v w ⟨_, hm f⟩ a).first
    have hb := (graph_relations μ v w ⟨_, hm f⟩ b).first
    rw [he] at ha
    exact ha.trans hb.symm
  · intro f
    have ha := (graph_relations μ v w ⟨_, hm f⟩ a).second
    have hb := (graph_relations μ v w ⟨_, hm f⟩ b).second
    rw [he] at ha
    exact ha.trans hb.symm

/-- The mixed hypothesis for the telescoping lemma, on the graph closure
of a flat coordinate chart. -/
theorem compatible (s t : ℤ → Domain μ v w) :
    Bilinear.Compatible (modes (fun j => (s j).val)) (modes (fun j => (t j).val)) :=
  compatible_of_relations (fun i j => graph_relations μ v w (s i) (t j))

end Billiards.Graph
