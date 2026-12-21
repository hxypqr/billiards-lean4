import Billiards.Calculus
import Billiards.Compactness

/-!
# Rigidity from local calculus and supported cutoffs

The same argument applies on the cone surface and on the two-frame lift.
The assumption on local operators concerns supported data at positive
radii only. Both the diagonal extraction and the order of limits are
proved here. A test pair represents one weak derivative by duality.
-/

open Filter Topology
open scoped InnerProductSpace
noncomputable section

namespace Billiards.Calculus

open Averages Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Flow E} {cut : ℝ → E →L[ℝ] E} {ω : ℝ} (D : Calculus F cut ω)

/-- Joint distributional kernel tested by bounded combinations of one
raising and one lowering derivative on the chosen angular mode. -/
def Flat (w : E) : Prop := ∀ (j : ℤ) (z t y : E),
  (∀ p, ⟪(D.modes p).P j, z⟫_ℂ + ⟪(D.modes p).Q j, t⟫_ℂ =
    ⟪(D.modes p).u j, y⟫_ℂ) → ⟪D.proj j w, y⟫_ℂ = 0

theorem flat_closed : IsClosed {w | D.Flat w} := by
  simp only [Flat, Set.setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_eq (by fun_prop) continuous_const

theorem one_mode {B : ℝ} (hB : 0 < B) (p : Packet F cut)
    (hg : ‖p.g‖ ≤ B) (hb : ‖p.b‖ ≤ B * p.r) (m : ℤ) :
    ‖(D.modes p).P m‖ ≤ D.C * B ^ 2 + (|ω| * B) ^ 2 + 1 := by
  apply Compactness.mode_bound hB D.Cpos p.pos (D.graph p p) (D.decay p)
    _ ((D.contraction _ p.pos _).trans hb) _ (D.expansion m p p)
  · rw [D.projected]
    exact (D.proj_norm _ _).trans ((D.contraction _ p.pos _).trans hg)
  · exact (D.gradient m _ p.pos _).trans (mul_le_mul_of_nonneg_left hg D.Cpos.le)

variable [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- Work at one fixed macroscopic tolerance. No bounds on the sum of
the energies are assumed. -/
theorem packet_limit (p : ℕ → Packet F cut) (w : E) {B : ℝ} (hB : 0 < B)
    (hs : Tendsto (fun n => (p n).r) atTop (𝓝[>] 0))
    (hg : ∀ n, ‖(p n).g‖ ≤ B) (hb : ∀ n, ‖(p n).b‖ ≤ B * (p n).r)
    (hw : ∀ z, Tendsto (fun n => ⟪(p n).g, z⟫_ℂ) atTop (𝓝 ⟪w, z⟫_ℂ)) :
    D.Flat w ∧ (ω ≠ 0 → w = 0) := by
  obtain ⟨φ, v, hφ, hv⟩ := Compactness.diagonal
    (f := fun n => (D.modes (p n)).P) (fun n => D.one_mode hB (p n) (hg n) (hb n))
  let q := p ∘ φ
  let x : ModeData E := ⟨fun j => D.proj j w, v, fun _ => 0⟩
  have hδ : Tendsto (fun i => (q i).r) atTop (𝓝[>] 0) := hs.comp hφ.tendsto_atTop
  let d : Transfer.Data x ω := {
    δ := fun i => (q i).r
    pos := fun i => (q i).pos
    shrink := hδ.mono_right nhdsWithin_le_nhds
    B := B
    Bpos := hB
    C := D.C
    Cpos := D.Cpos
    g := fun i => (q i).g
    v := w
    b := fun i => (q i).b
    bound := fun i => hg (φ i)
    residual := fun i => hb (φ i)
    weak := fun z => (hw z).comp hφ.tendsto_atTop
    S := fun i => D.S (q i).r
    A := fun m i => D.A m (q i).r
    contraction := fun i => D.contraction _ (q i).pos
    derivative := fun m i => D.gradient m _ (q i).pos
    tests := D.tests
    dense := D.dense
    smooth := fun y hy => (D.smooth y hy).comp hδ
    regular := fun m y hy => by
      obtain ⟨K, hK⟩ := D.regular m y hy
      exact ⟨K, fun i => hK _ (q i).pos⟩
    symmetry := fun i => D.symmetry (q i)
    exchange := fun m i k => D.exchange m (q i) (q k)
    approx := fun i => D.modes (q i)
    graph := fun i k => D.graph (q i) (q k)
    decay := fun i => D.decay (q i)
    project := D.proj
    projected := fun j i => D.projected (q i) j
    identified := fun _ => rfl
    weakP := hv
    expansion := fun m i k => D.expansion m (q i) (q k)
  }
  let s := d.toCriticalSequence
  have hsmall : s.SmallResidual := by
    apply s.smallResidual_of_norm
    intro j
    change Tendsto (fun n => residual (D.modes (q n)) ω j) atTop (𝓝 0)
    simp only [D.commute]
    have ht := ((D.proj (j + 1)).continuous.tendsto 0).comp d.residual_zero
    rw [map_zero] at ht
    exact ht
  obtain ⟨hz, hω⟩ := s.limit_rigidity hsmall (D.reconstruct w)
  refine ⟨?_, hω⟩
  intro j z t y htest
  have hv' := (s.weak.P j z).add (s.weak_lowering hsmall j t)
  have he (i : ℕ) : ⟪(s.approx i).P j, z⟫_ℂ + ⟪(s.approx i).Q j, t⟫_ℂ =
      ⟪(s.approx i).u j, y⟫_ℂ := htest (q i)
  simp only [he, (hz j).1, (hz j).2, inner_zero_left, add_zero] at hv'
  exact tendsto_nhds_unique (s.weak.u j y) hv'

local instance realHilbert : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

theorem critical : CriticalRigidity F cut {w | D.Flat w ∧ (ω ≠ 0 → w = 0)} := by
  intro ε g w M C hε hg hw
  have hpos : ∀ᶠ i in atTop, 0 < ε i := (tendsto_nhdsWithin_iff.mp hε).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  choose b hb using fun i => (hg i).2.2
  let p : ℕ → Packet F cut := fun n =>
    ⟨ε (n + N), hN _ (Nat.le_add_left N n), g (n + N), b (n + N),
      (hg _).1, (hb _).1⟩
  let B := max (max M C) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  apply D.packet_limit p w hB (hε.comp (tendsto_add_atTop_nat N))
  · intro n
    exact (hg (n + N)).2.1.trans ((le_max_left M C).trans (le_max_left _ _))
  · intro n
    exact (hb (n + N)).2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right M C).trans (le_max_left _ _)) (p n).pos.le)
  · intro z
    exact (complex_inner_tendsto hw z).comp (tendsto_add_atTop_nat N)

/-- First use the critical limit, then let the macroscopic tolerance vanish. -/
theorem spectral {f : E} (hf : ∀ t, F.op t f = f)
    {η : ℝ → ℝ} (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hc : ∀ᶠ s in 𝓝[>] (0 : ℝ), Cutoffs F cut f s (η s)) :
    D.Flat f ∧ (ω ≠ 0 → f = 0) := by
  have hz : IsClosed {w : E | ω ≠ 0 → w = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_singleton
  exact mem_of_cutoffs F cut (D.flat_closed.inter hz) D.critical hf hη hc

end Billiards.Calculus
