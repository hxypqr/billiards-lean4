import Billiards.Smoothing
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Approximation of a smoothed graph before angular projection

A fixed spatial smoothing radius controls all derivatives of the output.
It is enough to approximate the input in L². The smooth graph is preserved
by a rotating frame, and integration of that frame in the closed graph
recovers every shifted Fourier jet.
-/

noncomputable section
open MeasureTheory Filter Topology AddCircle
open scoped InnerProductSpace

namespace Billiards.GraphApproximation
open Averages Fourier Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} [Fact (0 < T)] (R : Action T E)

/-- Rotate the input and counter-rotate its two derivative components. -/
def rotate (t : AddCircle T) (a : Jet E) : Jet E :=
  let p := fourier (-1) t • R.act t (P a)
  let q := fourier 1 t • R.act t (Q a)
  (R.act t a.1, p + q, Complex.I • (p - q))

/-- Projection of the value shifts the two complex derivative indices in
opposite directions. -/
def project (j : ℤ) (a : Jet E) : Jet E :=
  let p := R.proj (j + 1) (P a)
  let q := R.proj (j - 1) (Q a)
  (R.proj j a.1, p + q, Complex.I • (p - q))

theorem continuous_project (j : ℤ) : Continuous (project R j) := by
  unfold project P Q
  fun_prop

variable [CompleteSpace E]

/-- The angular coefficient of the graph orbit, including both derivatives. -/
theorem integral_rotate (j : ℤ) (a : Jet E) :
    (∫ t, fourier (-j) t • rotate R t a ∂haarAddCircle) = project R j a := by
  let f (k : ℤ) (x : E) := fun t => fourier (-k) t • R.act t x
  have hi (k : ℤ) (x : E) : Integrable (f k x) haarAddCircle :=
    ((R.cont x).integrable_of_hasCompactSupport (.of_compactSpace _)).fourier_smul (-k)
  let p := f (j + 1) (P a)
  let q := f (j - 1) (Q a)
  have hp : Integrable p haarAddCircle := hi _ _
  have hq : Integrable q haarAddCircle := hi _ _
  have he (t : AddCircle T) :
      fourier (-j) t • rotate R t a =
        (f j a.1 t, p t + q t, Complex.I • (p t - q t)) := by
    simp only [rotate, Prod.smul_mk, f, p, q, smul_add, smul_sub,
      mul_left_comm (fourier (-j) t) Complex.I, smul_smul, ← fourier_add,
      show -(j + 1) = -j + -1 by omega, show -(j - 1) = -j + 1 by omega]
  simp_rw [he]
  have hadd : Integrable (fun t => p t + q t) haarAddCircle := hp.add hq
  have hsub : Integrable (fun t => Complex.I • (p t - q t)) haarAddCircle :=
    (hp.sub hq).smul Complex.I
  rw [integral_pair (hi j a.1) (hadd.prodMk hsub),
    integral_pair hadd hsub, integral_smul, integral_add hp hq, integral_sub hp hq]
  rfl

variable {R} {K : Submodule ℂ (Jet E)}

/-- The core need only be invariant under rotations. Angular projections
land in its closure by integration in the quotient by the closed graph. -/
theorem project_mem (hrot : ∀ t, ∀ a ∈ K, rotate R t a ∈ K) (j : ℤ) {a : Jet E}
    (ha : a ∈ K) : project R j a ∈ closure (K : Set (Jet E)) := by
  let H := K.topologicalClosure
  letI : IsClosed (H : Set (Jet E)) := K.isClosed_topologicalClosure
  have hi : Integrable (fun t => fourier (-j) t • rotate R t a) haarAddCircle := by
    have hc : Continuous fun t => fourier (-j) t • rotate R t a := by
      have h := R.cont
      unfold rotate
      fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change project R j a ∈ H
  rw [← integral_rotate, ← Submodule.Quotient.mk_eq_zero H]
  change H.mkQL (∫ t, fourier (-j) t • rotate R t a ∂haarAddCircle) = 0
  rw [← H.mkQL.integral_comp_comm hi]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun t => (Submodule.Quotient.mk_eq_zero H).mpr
    (K.le_topologicalClosure (K.smul_mem _ (hrot t a ha)))

variable {F : Flow E} {cut : ℝ → E →L[ℝ] E} {ω : ℝ}
    {S X D : E →L[ℂ] E} {V : Set E}

omit [CompleteSpace E] in
/-- The derivative of the regularized orbit passes from a dense class to
its L² closure. At fixed radius, convergence is uniform in time because
the underlying flow is contractive. -/
theorem derivative_of_dense {g : E} (hg : g ∈ closure V) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x ∈ V, ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun s => S (F.op (-s) x)) (X (F.op (-t) x)) t) :
    HasDerivAt (fun s => S (F.op (-s) g)) (X g) 0 := by
  letI := mem_closure_iff_nhdsWithin_neBot.mp hg
  let f : E → ℝ → E := fun x t => S (F.op (-t) x)
  let d : E → ℝ → E := fun x t => X (F.op (-t) x)
  have hu : TendstoUniformly d (d g) (𝓝[V] g) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hl : Tendsto (fun x => ‖X‖ * ‖g - x‖) (𝓝[V] g) (𝓝 0) := by
      have hc : Continuous (fun x => ‖X‖ * ‖g - x‖) := by fun_prop
      simpa using (hc.tendsto g).mono_left (nhdsWithin_le_nhds (s := V))
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with x hx t
    dsimp only [d]
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    exact lt_of_le_of_lt ((X.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (F.contract _ _) (norm_nonneg X))) hx
  have hp (t : ℝ) : Tendsto (fun x => f x t) (𝓝[V] g) (𝓝 (f g t)) :=
    ((S.continuous.comp (F.op (-t)).continuous).tendsto _).mono_left nhdsWithin_le_nhds
  have hh := hasDerivAt_of_tendstoUniformlyOn (f := f) (g := f g) isOpen_Ioo
    (s := Set.Ioo (-δ) δ) hu.tendstoUniformlyOn
    (eventually_mem_nhdsWithin.mono hd) (fun t _ => hp t) ⟨neg_lt_zero.mpr hδ, hδ⟩
  simpa only [f, d, neg_zero, F.zero] using hh

/-- Only unprojected smoothed triples for dense inputs are required in
the core. No convergence of unsmoothed generator derivatives is assumed. -/
theorem membership_at_radius (p : Packet F cut) (hg : p.g ∈ closure V)
    (hrot : ∀ t, ∀ a ∈ K, rotate R t a ∈ K)
    (hs : ∀ x ∈ V, (S x, X x, Complex.I • D x) ∈ K)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x ∈ V, ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun s => S (F.op (-s) x))
        ((X - (Complex.I * (ω : ℂ)) • S) (F.op (-t) x)) t)
    (j : ℤ) :
    (Jets.Input.mk (S p.g) (S p.b) (D p.g)).jet R ω j ∈ closure (K : Set (Jet E)) := by
  have h₁ := derivative_of_dense hg hδ hd
  have h₂ := (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) p.deriv
  have he : X p.g = S p.b + (Complex.I * (ω : ℂ)) • S p.g := by
    exact sub_eq_iff_eq_add.mp (h₁.unique h₂)
  let G : E → Jet E := fun x => (S x, X x, Complex.I • D x)
  have hc : Continuous G := by unfold G; fun_prop
  have hmem : project R j (G p.g) ∈ closure (K : Set (Jet E)) :=
    closure_minimal (s := V)
      (t := (project R j ∘ G) ⁻¹' closure (K : Set (Jet E)))
      (fun x hx => project_mem hrot j (hs x hx))
      (isClosed_closure.preimage ((continuous_project R j).comp hc)) hg
  have hj : project R j (G p.g) =
      (Jets.Input.mk (S p.g) (S p.b) (D p.g)).jet R ω j := by
    simp only [project, G, P, Q, Jets.Input.jet, Jets.Input.coefficients, Jets.Input.X,
      smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg,
      he, map_smul]
  rwa [hj] at hmem

/-- Conditions on smooth representatives that imply the membership
field of `Smoothing` simultaneously for every radius and Fourier index.
The interval of local commutation may shrink with the smoothing radius. -/
structure Approximation (F : Flow E) (cut : ℝ → E →L[ℝ] E) (ω : ℝ)
    (R : Action T E) (S D : ℝ → E →L[ℂ] E) (K : Submodule ℂ (Jet E)) where
  rotate_mem : ∀ t, ∀ a ∈ K, rotate R t a ∈ K
  X : ℝ → E →L[ℂ] E
  smooth : ℝ → Set E
  dense : ∀ r, 0 < r → ∀ x, cut r x = 0 → x ∈ closure (smooth r)
  graph : ∀ r, 0 < r → ∀ x ∈ smooth r, (S r x, X r x, Complex.I • D r x) ∈ K
  local_deriv : ∀ r, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ smooth r,
    ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt (fun s => S r (F.op (-s) x))
      ((X r - (Complex.I * (ω : ℂ)) • S r) (F.op (-t) x)) t

theorem Approximation.membership {S D : ℝ → E →L[ℂ] E}
    (A : Approximation F cut ω R S D K) (p : Packet F cut) (j : ℤ) :
    (Jets.Input.mk (S p.r p.g) (S p.r p.b) (D p.r p.g)).jet R ω j ∈
      closure (K : Set (Jet E)) := by
  obtain ⟨δ, hδ, hd⟩ := A.local_deriv p.r p.pos
  exact membership_at_radius p (A.dense p.r p.pos _ p.supp)
    A.rotate_mem (A.graph p.r p.pos) hδ hd j

namespace Approximation

variable {S D : ℝ → E →L[ℂ] E} (A : Approximation F cut ω R S D K)

omit [CompleteSpace E] [Fact (0 < T)] in
/-- Pass a continuous identity from the smooth class to every input that
vanishes on the forbidden region at this scale. -/
theorem extend {r : ℝ} (hr : 0 < r) {g : E} (hg : cut r g = 0)
    {f h : E → ℂ} (hf : Continuous f) (hh : Continuous h)
    (he : ∀ x ∈ A.smooth r, f x = h x) : f g = h g :=
  closure_minimal (t := {x | f x = h x}) (fun x hx => he x hx) (isClosed_eq hf hh)
    (A.dense r hr g hg)

/-- Assemble the smoothing input without any hypothesis on derivative
packets. Symmetry is tested on the dense supported class. The interior
identity is tested on two smooth inputs at independent radii. -/
def smoothing {c : ℝ} (hc : 0 < c)
    (hS : ∀ r, 0 < r → ∀ x, ‖S r x‖ ≤ ‖x‖)
    (hD : ∀ r, 0 < r → ∀ x, r * ‖D r x‖ ≤ c * ‖x‖)
    {tests : Set E} (hd : Dense tests)
    (hs : ∀ y ∈ tests, Tendsto (fun r => S r y) (𝓝[>] 0) (𝓝 y))
    (hr : ∀ y ∈ tests, ∃ B : ℝ, ∀ r, 0 < r → ‖D r y‖ ≤ B)
    (ha : ∀ r, 0 < r → ∀ j v, R.proj j (S r v) = S r (R.proj j v))
    (hp : ∀ r, 0 < r → ∀ j v, cut r v = 0 → cut r (R.proj j v) = 0)
    (hsym : ∀ r, 0 < r → ∀ x ∈ A.smooth r, ∀ y ∈ tests, ⟪S r x, y⟫_ℂ = ⟪x, S r y⟫_ℂ)
    (hint : ∀ r, 0 < r → ∀ s, 0 < s → ∀ x ∈ A.smooth r, ∀ y ∈ A.smooth s,
      ⟪S s (D r x), y⟫_ℂ = ⟪D s (S r x), y⟫_ℂ)
    (hrel : ∀ a ∈ K, ∀ b ∈ K, Relations a b) :
    Smoothing F cut ω R where
  S := S
  D := D
  C := c
  pos := hc
  contraction := hS
  gradient := hD
  tests := tests
  dense := hd
  smooth := hs
  regular := hr
  angular := ha
  supported := hp
  symmetry r hr x hx y := by
    apply A.extend hr hx (f := fun v => ⟪S r v, y⟫_ℂ) (h := fun v => ⟪v, S r y⟫_ℂ)
      (by fun_prop) (by fun_prop)
    intro v hv
    exact closure_minimal (t := {z | ⟪S r v, z⟫_ℂ = ⟪v, S r z⟫_ℂ})
      (fun z hz => hsym r hr v hv z hz) (isClosed_eq (by fun_prop) (by fun_prop)) (hd y)
  interior p s hs y hy := by
    apply A.extend p.pos p.supp (f := fun x => ⟪S s (D p.r x), y⟫_ℂ)
      (h := fun x => ⟪D s (S p.r x), y⟫_ℂ) (by fun_prop) (by fun_prop)
    intro x hx
    exact A.extend hs hy (f := fun z => ⟪S s (D p.r x), z⟫_ℂ)
      (h := fun z => ⟪D s (S p.r x), z⟫_ℂ) (by fun_prop) (by fun_prop)
      (hint p.r p.pos s hs x hx)
  core := K
  relations := hrel
  membership := A.membership

end Approximation

end Billiards.GraphApproximation
