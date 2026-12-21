import Billiards.Polygon
import Billiards.Velocity
import Billiards.Field
import Billiards.Koopman

/-!
# Polygonal flow, from the angular criterion to the doubled surface

The rational obstruction uses only a measurable velocity projection with
full angular measure class and finite collision words. The positive implication
takes geometric data on the double. In particular the local calculus, tubular
bound and local interpretation of the distributional kernel are hypotheses.
-/

noncomputable section
open Real MeasureTheory Filter Topology Function

namespace Billiards.Polygon
open Billiards.Velocity

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ}
    {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X} {v : S → Direction}

/-- Reflections listed in chronological order. -/
def follow (a : Fin (n + 1) → ℝ) : List (Fin (n + 1)) → Direction → Direction
  | [], x => x
  | i :: w, x => follow a w (reflect (a i) x)

/-- At each fixed time the velocity is given almost everywhere by some finite
word. The word may depend on time and on the starting point. -/
def FiniteWords (μ : Measure S) (φ : ℝ → S → S) (v : S → Direction)
    (a : Fin (n + 1) → ℝ) : Prop :=
  ∀ t, ∀ᵐ s ∂μ, ∃ w, v (φ t s) = follow a w (v s)

theorem velocity_injective : Injective velocity := by
  intro x y h
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [velocity_coe, velocity_coe] at h
  have hc := congrArg Complex.re h
  have hs := congrArg Complex.im h
  exact Real.Angle.cos_sin_inj (θ := u) (ψ := w) hc hs

/-- Elastic update of a Euclidean velocity by an actual finite collision word. -/
def bounce (a : Fin (n + 1) → ℝ) (u : ℂ) (i : Fin (n + 1)) : ℂ :=
  u - (2 * inner ℝ u (normal (a i))) • normal (a i)

theorem velocity_follow (a : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) (x : Direction) :
    velocity (follow a w x) = w.foldl (bounce a) (velocity x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [follow, ih, velocity_reflect, List.foldl_cons]
    rfl

/-- Thus the finite-word assumption can be supplied in Cartesian coordinates. -/
theorem finiteWords_of_elastic
    (h : ∀ t, ∀ᵐ s ∂μ, ∃ w : List (Fin (n + 1)),
      velocity (v (φ t s)) = w.foldl (bounce a) (velocity (v s))) :
    FiniteWords μ φ v a := by
  intro t
  filter_upwards [h t] with s hs
  obtain ⟨w, hw⟩ := hs
  exact ⟨w, velocity_injective (hw.trans (velocity_follow a w (v s)).symm)⟩

theorem fixed_word {b : Direction → ℂ}
    (hb : ∀ i, b ∘ reflect (a i) =ᵐ[volume] b) (w : List (Fin (n + 1))) :
    b ∘ follow a w =ᵐ[volume] b := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons i _ ih =>
    exact ((reflect_preserving (a i)).quasiMeasurePreserving.ae_eq_comp ih).trans (hb i)

/-- The countable intersection over collision words is taken before selecting
a possibly orbit-dependent word. No measurable selection is required. -/
theorem FiniteWords.fixed (hw : FiniteWords μ φ v a)
    (hv : Measure.QuasiMeasurePreserving v μ volume) {b : Direction → ℂ}
    (hb : ∀ i, b ∘ reflect (a i) =ᵐ[volume] b) (t : ℝ) :
    ∀ᵐ s ∂μ, b (v (φ t s)) = b (v s) := by
  have he : ∀ᵐ x ∂volume, ∀ w, b (follow a w x) = b x :=
    ae_all_iff.mpr (fixed_word hb)
  filter_upwards [hw t, hv.ae he] with s hs hx
  obtain ⟨w, h⟩ := hs
  exact (congrArg b h).trans (hx w)

theorem harmonic_fixed_word {q : ℕ} (hq : ∀ i, q • twice (a i - a 0) = 0)
    (w : List (Fin (n + 1))) (x : Direction) :
    harmonic (a 0) q (follow a w x) = harmonic (a 0) q x := by
  induction w generalizing x with
  | nil => rfl
  | cons i _ ih =>
    rw [follow, ih]
    exact congrFun (harmonic_invariant (a 0) (a i) q (hq i)) x

/-- The obstructing angular function is bounded even before using the
velocity distribution. Its pullback is therefore L² for any finite table. -/
theorem harmonic_pull_memLp [IsFiniteMeasure μ] (hv : Measurable v) (u : ℝ) (q : ℕ) :
    MemLp (harmonic u q ∘ v) 2 μ := by
  apply MemLp.of_bound ((continuous_harmonic u q).measurable.comp hv).aestronglyMeasurable 1
  filter_upwards with s
  rw [comp_apply, harmonic, Complex.norm_real, Real.norm_eq_abs, ← Real.Angle.cos_toReal]
  exact Real.abs_cos_le_one _

/-- The explicit cosine obstruction. This needs no doubling construction,
spectral input, or lower bound on distances between collisions. -/
theorem rational_obstruction (hv : Measurable v)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hw : FiniteWords μ φ v a)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = π - β i)
    (hrat : ∀ i, ¬ Irrational (β i / π)) :
    ∃ q : ℕ, q ≠ 0 ∧
      (∀ t, ∀ᵐ s ∂μ, harmonic (a 0) q (v (φ t s)) = harmonic (a 0) q (v s)) ∧
      ¬ ∃ c, harmonic (a 0) q ∘ v =ᵐ[μ] const S c := by
  have hr : ∀ i : Fin n, ¬ Irrational ((a i.succ - a i.castSucc) / π) := by
    intro i
    rw [hturn, irrational_turn_iff]
    exact hrat i
  obtain ⟨q, hq, hd⟩ := common_denominator a hr
  refine ⟨q, hq, ?_, ?_⟩
  · intro t
    filter_upwards [hw t] with s hs
    obtain ⟨w, h⟩ := hs
    rw [h, harmonic_fixed_word hd]
  · rintro ⟨c, hc⟩
    have he : ∀ᵐ x ∂μ.map v, harmonic (a 0) q x = c :=
      (ae_map_iff hv.aemeasurable
        (measurableSet_eq_fun (continuous_harmonic _ _).measurable measurable_const)).mpr hc
    exact harmonic_nonconstant (a 0) hq ⟨c, he.filter_mono hfull.ae_le⟩

theorem irrational_of_ergodicFlow (hv : Measurable v)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hw : FiniteWords μ φ v a)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = π - β i)
    (he : ErgodicFlow μ φ) : ∃ i, Irrational (β i / π) := by
  by_contra h
  obtain ⟨q, _, hi, hn⟩ := rational_obstruction hv hfull hw hturn (not_exists.mp h)
  exact hn (he.ae_constant ((continuous_harmonic _ q).measurable.comp hv) hi)

/-- A factor map from the doubled phase space to the physical table. -/
structure Folding (ν : Measure X) (μ : Measure S) (ψ : ℝ → X → X) (φ : ℝ → S → S) where
  fold : X → S
  preserve : MeasurePreserving fold ν μ
  intertwine : ∀ t, ∀ᵐ x ∂ν, fold (ψ t x) = φ t (fold x)

namespace Folding

variable (P : Folding ν μ ψ φ)

/-- Eigenfunctions pull back isometrically, with a separate conull set at each time. -/
theorem pull_eigenfunction (hp : ∀ t, MeasurePreserving (ψ t) ν ν)
    {ω : ℝ} {f : Lp ℂ 2 μ} (hf : Eigenfunction μ φ ω f) :
    Eigenfunction ν ψ ω (Lp.compMeasurePreserving P.fold P.preserve f) := by
  intro t
  have he := Lp.coeFn_compMeasurePreserving f P.preserve
  filter_upwards [(hp t).quasiMeasurePreserving.ae he, he, P.intertwine t,
    P.preserve.quasiMeasurePreserving.ae (hf t)] with x hx hx' ht h
  rw [hx, hx', comp_apply, comp_apply, ht, h]

end Folding

/-- Analytic data on the double for one time frequency. -/
structure DoubleAnalysis (ν : Measure X) (ψ : ℝ → X → X) (ω : ℝ) where
  dynamics : Koopman.Dynamics ν ψ
  radius : X → ℝ
  measurable : Measurable radius
  lipschitz : ∀ᵐ x ∂ν, ∀ t u, |radius (ψ t x) - radius (ψ u x)| ≤ |t - u|
  L : ℝ
  C : ℝ
  nonneg : 0 ≤ C
  tube : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ν {x | radius x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2)
  calculus : Calculus (dynamics.flow ω) (Cutoff.projection ν measurable L) ω

namespace DoubleAnalysis

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] {ω : ℝ}
    (A : DoubleAnalysis ν ψ ω) (P : Folding ν μ ψ φ)

theorem pull_rigidity {f : Lp ℂ 2 μ} (hf : Eigenfunction μ φ ω f) :
    A.calculus.Flat (Lp.compMeasurePreserving P.fold P.preserve f) ∧ (ω ≠ 0 → f = 0) := by
  obtain ⟨hflat, hzero⟩ := eigenfunction_rigidity A.dynamics.preserve A.measurable
    (A.dynamics.twisted ω) A.lipschitz A.nonneg A.tube A.calculus
    (P.pull_eigenfunction A.dynamics.preserve hf)
  refine ⟨hflat, fun hω => norm_eq_zero.mp ?_⟩
  rw [← Lp.norm_compMeasurePreserving f P.preserve, hzero hω, norm_zero]

end DoubleAnalysis

/-- A section into the first sheet and two parametrized half-charts for
each side. The common base measure `η` can be taken on a reference half-disk.
The parametrizations need only pull null sets back to null sets. -/
structure Charts (P : Folding ν μ ψ φ) (η : Measure Y) (v : S → Direction)
    (a : Fin (n + 1) → ℝ) where
  first : S → X
  first_qmp : Measure.QuasiMeasurePreserving first μ ν
  section_ae : ∀ᵐ s ∂μ, P.fold (first s) = s
  left : Fin (n + 1) → Y × Direction → X
  right : Fin (n + 1) → Y × Direction → X
  left_qmp : ∀ i, Measure.QuasiMeasurePreserving (left i) (η.prod volume) ν
  right_qmp : ∀ i, Measure.QuasiMeasurePreserving (right i) (η.prod volume) ν
  left_angle : ∀ i, ∀ᵐ z ∂η.prod volume, v (P.fold (left i z)) = z.2
  right_angle : ∀ i, ∀ᵐ z ∂η.prod volume, v (P.fold (right i z)) = reflect (a i) z.2

namespace Charts

variable {P : Folding ν μ ψ φ} (B : Charts P η v a)

/-- Independence of position on the first sheet and on each unfolded chart.
Each side has its own local angular datum. No reflection invariance is assumed. -/
def LocallyAngular (F : Lp ℂ 2 ν) : Prop :=
  (∃ b : Direction → ℂ, MemLp b 2 volume ∧ ∀ᵐ s ∂μ, F (B.first s) = b (v s)) ∧
  ∀ i, ∃ c : Direction → ℂ,
    (∀ᵐ z ∂η.prod volume, F (B.left i z) = c z.2) ∧
    (∀ᵐ z ∂η.prod volume, F (B.right i z) = c z.2)

/-- The two sides of every chart yield the same physical direction function.
Comparison over their interiors avoids any use of traces on the seam. -/
theorem descend [NeZero η] {f : S → ℂ} {F : Lp ℂ 2 ν}
    (hpull : ∀ᵐ x ∂ν, F x = f (P.fold x)) (hloc : B.LocallyAngular F) :
    ∃ b : Direction → ℂ, MemLp b 2 volume ∧ f =ᵐ[μ] b ∘ v ∧
      ∀ i, b ∘ reflect (a i) =ᵐ[volume] b := by
  obtain ⟨⟨b, hb, he⟩, hcharts⟩ := hloc
  have hphys : f =ᵐ[μ] b ∘ v := by
    filter_upwards [B.first_qmp.ae hpull, B.section_ae, he] with s hs hsec hb'
    rw [hsec] at hs
    exact hs.symm.trans hb'
  have hdouble : ∀ᵐ x ∂ν, F x = b (v (P.fold x)) := by
    filter_upwards [hpull, P.preserve.quasiMeasurePreserving.ae hphys] with x hx hx'
    exact hx.trans hx'
  refine ⟨b, hb, hphys, ?_⟩
  intro i
  obtain ⟨c, hl, hr⟩ := hcharts i
  refine fixed_of_unfolded_facet (F := fun z => F (B.left i z))
    (F' := fun z => F (B.right i z)) ?_ ?_ hl hr
  · filter_upwards [(B.left_qmp i).ae hdouble, B.left_angle i] with z hz hangle
    rw [hz, hangle]
  · filter_upwards [(B.right_qmp i).ae hdouble, B.right_angle i] with z hz hangle
    rw [hz, hangle]

variable [NeZero η] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (A : DoubleAnalysis ν ψ 0)

/-- The only local analytic bridge still needed here is that the joint
distributional kernel consists of locally angular functions. -/
theorem invariant_data (hlocal : ∀ F, A.calculus.Flat F → B.LocallyAngular F)
    {f : S → ℂ} (hf : MemLp f 2 μ)
    (hi : ∀ t, ∀ᵐ s ∂μ, f (φ t s) = f s) :
    ∃ b : Direction → ℂ, MemLp b 2 volume ∧ f =ᵐ[μ] b ∘ v ∧
      ∀ i, b ∘ reflect (a i) =ᵐ[volume] b := by
  let F := (hf.comp_measurePreserving P.preserve).toLp (f ∘ P.fold)
  have he : ∀ᵐ x ∂ν, F x = f (P.fold x) := (hf.comp_measurePreserving P.preserve).coeFn_toLp
  have heig : Eigenfunction ν ψ 0 F := by
    intro t
    filter_upwards [(A.dynamics.preserve t).quasiMeasurePreserving.ae he,
      he, P.intertwine t, P.preserve.quasiMeasurePreserving.ae (hi t)] with x hx hx' ht h
    rw [hx, ht, h, hx']
    simp
  have hk := (eigenfunction_rigidity A.dynamics.preserve A.measurable
    (A.dynamics.twisted 0) A.lipschitz A.nonneg A.tube A.calculus heig).1
  exact B.descend he (hlocal F hk)

/-- Exact zero-frequency description with no rationality restriction. -/
theorem invariant_iff (hlocal : ∀ F, A.calculus.Flat F → B.LocallyAngular F)
    (hv : Measure.QuasiMeasurePreserving v μ volume)
    (hw : FiniteWords μ φ v a) (hm : ∀ t, Measurable (φ t))
    {f : S → ℂ} (hf : MemLp f 2 μ) :
    (∀ t, ∀ᵐ s ∂μ, f (φ t s) = f s) ↔
    ∃ b : Direction → ℂ, MemLp b 2 volume ∧ f =ᵐ[μ] b ∘ v ∧
      ∀ i, b ∘ reflect (a i) =ᵐ[volume] b := by
  refine ⟨B.invariant_data A hlocal hf, ?_⟩
  rintro ⟨b, _, he, hfix⟩ t
  have hp : MeasurePreserving (φ t) μ μ := by
    refine ⟨hm t, ?_⟩
    calc
      μ.map (φ t) = (ν.map P.fold).map (φ t) := by rw [P.preserve.map_eq]
      _ = ν.map (φ t ∘ P.fold) := Measure.map_map (hm t) P.preserve.measurable
      _ = ν.map (P.fold ∘ ψ t) := (Measure.map_congr (P.intertwine t)).symm
      _ = μ := (P.preserve.comp (A.dynamics.preserve t)).map_eq
  filter_upwards [hp.quasiMeasurePreserving.ae he, he, hw.fixed hv hfix t] with s hs hs' h
  exact hs.trans (h.trans hs'.symm)

/-- The conditional polygonal ergodicity criterion. The direction measure
may be normalized or unnormalized, as only its null sets matter. -/
theorem ergodicFlow_iff_irrational [IsFiniteMeasure μ]
    (hlocal : ∀ F, A.calculus.Flat F → B.LocallyAngular F)
    (hv : Measure.QuasiMeasurePreserving v μ volume)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hw : FiniteWords μ φ v a)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = π - β i) :
    ErgodicFlow μ φ ↔ ∃ i, Irrational (β i / π) := by
  refine ⟨irrational_of_ergodicFlow hv.measurable hfull hw hturn, fun h => ?_⟩
  have hr := (rigidity_iff_irrational_interior_angle a β hturn).mpr h
  apply ergodicFlow_of_L2
  intro f hf hi
  obtain ⟨b, hb, heq, hfix⟩ := B.invariant_data A hlocal hf hi
  obtain ⟨c, hc⟩ := hr b hb hfix
  exact ⟨c, heq.trans (hv.ae_eq_comp hc)⟩

end Charts

end Billiards.Polygon
