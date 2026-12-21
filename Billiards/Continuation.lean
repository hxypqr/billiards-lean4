import Billiards.PartialFlight

/-!
# The maximal regular flow obtained by continuation

The only dynamical input is a reversible-time local rule on a scale
proportional to the singular radius. We continue it through overlapping
time intervals. The group law on survival domains follows by uniqueness,
including when the two increments have opposite signs.
-/

noncomputable section
open Set Filter Topology
namespace Billiards.Regular

variable {X : Type*} [TopologicalSpace X] {g : ℝ → X → X}
    {I J : Set ℝ} {p q : ℝ → X} {a b t : ℝ}

/-- A path locally given by the flight rule. -/
structure Arc (g : ℝ → X → X) (I : Set ℝ) (p : ℝ → X) : Prop where
  opened : IsOpen I
  connected : IsPreconnected I
  cont : ∀ t ∈ I, ContinuousAt p t
  local_eq : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, p u = g (u - t) (p t)

namespace Arc

theorem shift (hp : Arc g I p) (a : ℝ) :
    Arc g ((fun t => t - a) ⁻¹' I) (fun t => p (t - a)) := by
  have h : (fun t => t - a) ⁻¹' I = (fun t => t + a) '' I := by
    ext u
    exact ⟨fun hu => ⟨u-a, hu, sub_add_cancel _ _⟩, by
      rintro ⟨v, hv, rfl⟩
      simpa using hv⟩
  refine ⟨hp.opened.preimage (by fun_prop), ?_,
    fun t ht => (hp.cont _ ht).comp (f := fun u => u - a) (show ContinuousAt (fun u => u - a) t by fun_prop), ?_⟩
  · rw [h]
    exact hp.connected.image _ (by fun_prop)
  · intro t ht
    have hv : Tendsto (fun u => u - a) (𝓝 t) (𝓝 (t - a)) :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [hv.eventually (hp.local_eq _ ht)] with u hu
    simpa only [sub_sub_sub_cancel_right] using hu

variable [T2Space X]

/-- Two continuations agreeing at a time agree throughout their overlap. -/
theorem unique (hp : Arc g I p) (hq : Arc g J q) (ha : a ∈ I ∩ J)
    (he : p a = q a) : EqOn p q (I ∩ J) := by
  let A := {u | u ∈ I ∩ J ∧ p u = q u}
  let B := {u | u ∈ I ∩ J ∧ p u ≠ q u}
  have ho := hp.opened.inter hq.opened
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    filter_upwards [ho.mem_nhds hu.1, hp.local_eq u hu.1.1, hq.local_eq u hu.1.2]
      with v hv hpv hqv
    exact ⟨hv, by rw [hpv, hu.2, hqv]⟩
  have hB : IsOpen B := by
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    have hpair : ContinuousAt (fun x => (p x, q x)) u :=
      (hp.cont u hu.1.1).prodMk_nhds (hq.cont u hu.1.2)
    have hne : ∀ᶠ v in 𝓝 u, p v ≠ q v :=
      hpair.eventually (isClosed_diagonal.isOpen_compl.eventually_mem hu.2)
    filter_upwards [ho.mem_nhds hu.1, hne] with v hv hn
    exact ⟨hv, hn⟩
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hs : I ∩ J ⊆ A ∪ B := fun x hx =>
    (eq_or_ne (p x) (q x)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  have hi := (hp.connected.ordConnected.inter hq.connected.ordConnected).isPreconnected
  exact fun _ hx =>
    (hi.subset_left_of_subset_union hA hB hdis hs ⟨a, ha, ha, he⟩ hx).2

theorem join (hp : Arc g I p) (hq : Arc g J q) (ha : a ∈ I ∩ J)
    (he : p a = q a) :
    ∃ w, Arc g (I ∪ J) w ∧ EqOn w p I ∧ EqOn w q J := by
  classical
  let w := I.piecewise p q
  have hi : EqOn w p I := fun t ht => by simp [w, ht]
  have hj : EqOn w q J := by
    intro t ht
    by_cases h : t ∈ I
    · exact (hi h).trans (hp.unique hq ha he ⟨h,ht⟩)
    · simp [w, h]
  have hl {U : Set ℝ} {f : ℝ → X} (hf : Arc g U f) (hw : EqOn w f U) (u : ℝ)
      (hu : u ∈ U) : ContinuousAt w u ∧ ∀ᶠ v in 𝓝 u, w v = g (v - u) (w u) := by
    have hw' : w =ᶠ[𝓝 u] f :=
      (hf.opened.eventually_mem hu).mono fun _ hv => hw hv
    refine ⟨(hf.cont u hu).congr hw'.symm, ?_⟩
    filter_upwards [hw', hf.local_eq u hu] with v hv he'
    rw [hv, he', hw hu]
  have hboth (u) (hu : u ∈ I ∪ J) := Or.elim hu (hl hp hi u) (hl hq hj u)
  exact ⟨w, ⟨hp.opened.union hq.opened, hp.connected.union a ha.1 ha.2 hq.connected,
    fun u hu => (hboth u hu).1, fun u hu => (hboth u hu).2⟩, hi, hj⟩

end Arc

def Reaches (g : ℝ → X → X) (x : X) (t : ℝ) (y : X) : Prop :=
  ∃ I p, Arc g I p ∧ 0 ∈ I ∧ t ∈ I ∧ p 0 = x ∧ p t = y

namespace Reaches
variable {x y z : X}

theorem reverse (h : Reaches g x t y) : Reaches g y (-t) x := by
  obtain ⟨I, p, hp, h₀, ht, rfl, rfl⟩ := h
  exact ⟨_, _, hp.shift (-t), by simpa using ht, by simpa using h₀, by simp, by simp⟩

variable [T2Space X]

theorem unique (h : Reaches g x t y) (h' : Reaches g x t z) : y = z := by
  obtain ⟨_, _, hp, h₀, ht, hp₀, rfl⟩ := h
  obtain ⟨_, _, hq, h₁, hu, hq₀, rfl⟩ := h'
  exact hp.unique hq ⟨h₀, h₁⟩ (hp₀.trans hq₀.symm) ⟨ht, hu⟩

theorem trans (h : Reaches g x a y) (h' : Reaches g y b z) : Reaches g x (b+a) z := by
  obtain ⟨I, p, hp, h₀, ha, hx, hy⟩ := h
  obtain ⟨J, q, hq, hj, hb, hy', hz⟩ := h'
  obtain ⟨w, hw, hw₁, hw₂⟩ := hp.join (hq.shift a)
    ⟨ha, by simpa using hj⟩ (by simpa using hy.trans hy'.symm)
  have hba : b+a ∈ (fun t => t-a) ⁻¹' J := by simpa using hb
  exact ⟨_, w, hw, Or.inl h₀, Or.inr hba, (hw₁ h₀).trans hx,
    (hw₂ hba).trans (by simpa using hz)⟩

end Reaches

/-- Only straight flights in a local chart need be specified. Values of
`step` outside this small interval do not enter the continuation. -/
structure Launch (X : Type*) [TopologicalSpace X] (r : X → ℝ) where
  step : ℝ → X → X
  scale : ℝ
  pos : 0 < scale
  radius : ∀ x, 0 < r x
  start : ∀ x, step 0 x = x
  arc : ∀ x, Arc step {t | |t| < scale * r x} (fun t => step t x)
  speed : ∀ x t, |t| < scale * r x → |r (step t x) - r x| ≤ |t|

namespace Launch
variable {r : X → ℝ} (L : Launch X r)

def dom (t : ℝ) := {x | ∃ y, Reaches L.step x t y}

open Classical in
def flow (t : ℝ) (x : X) : X := if h : x ∈ L.dom t then
    Classical.choose (show ∃ y, Reaches L.step x t y from h)
  else x

theorem travels {x : X} (h : x ∈ L.dom t) : Reaches L.step x t (L.flow t x) := by
  rw [flow, dif_pos h]
  exact Classical.choose_spec (show ∃ y, Reaches L.step x t y from h)

theorem short {x : X} (h : |t| < L.scale * r x) :
    Reaches L.step x t (L.step t x) :=
  ⟨_, _, L.arc x, by simpa using mul_pos L.pos (L.radius x), h, L.start x, rfl⟩

variable [T2Space X]

theorem value {x y : X} (h : Reaches L.step x t y) : L.flow t x = y :=
  (L.travels (show x ∈ L.dom t from ⟨_, h⟩)).unique h

theorem origin (x : X) : L.flow 0 x = x :=
  (L.value (L.short (by simpa using mul_pos L.pos (L.radius x)))).trans (L.start x)

/-- The domain is an open interval in time, and the extension agrees
locally with each of its defining arcs. -/
theorem near {x : X} (h : x ∈ L.dom t) :
    ContinuousAt (fun u => L.flow u x) t ∧
    ∀ᶠ u in 𝓝 t, x ∈ L.dom u ∧ L.flow u x = L.step (u - t) (L.flow t x) := by
  obtain ⟨I, p, hp, h₀, ht, hx, he⟩ := L.travels h
  have hv (u) (hu : u ∈ I) : Reaches L.step x u (p u) := ⟨_, _, hp, h₀, hu, hx, rfl⟩
  constructor
  · refine (hp.cont t ht).congr ?_
    filter_upwards [hp.opened.mem_nhds ht] with u hu
    exact (L.value (hv u hu)).symm
  · filter_upwards [hp.opened.mem_nhds ht, hp.local_eq t ht] with u hu hq
    exact ⟨⟨_, hv u hu⟩, (L.value (hv u hu)).trans (hq.trans (by rw [he]))⟩

theorem domain_shift {x : X} (s t : ℝ) (ht : x ∈ L.dom t) :
    L.flow t x ∈ L.dom s ↔ x ∈ L.dom (s+t) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, (L.travels ht).trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa using (L.travels ht).reverse.trans hy⟩

def flight : PartialFlight L.flow r where
  dom := L.dom
  zero := L.origin
  segment := by
    intro x t u h hu
    obtain ⟨I, p, hp, h₀, ht, hx, _⟩ := L.travels h
    exact ⟨p u, _, _, hp, h₀, hp.connected.ordConnected.uIcc_subset h₀ ht hu, hx, rfl⟩
  shift := L.domain_shift
  add := by
    intro x s t ht h
    exact L.value ((L.travels ht).trans (L.travels ((L.domain_shift s t ht).mpr h)))
  scale := L.scale
  positive := L.pos
  radius_pos := L.radius
  local_step := by
    intro x t h
    exact ⟨⟨_, L.short h⟩, by rw [L.value (L.short h)]; exact L.speed x t h⟩

end Launch
end Billiards.Regular
