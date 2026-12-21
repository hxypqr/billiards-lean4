import Billiards.Billiard
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A glued realization of the polygonal phase space

Embed the two copies in a finite product. A signed height separates
the sheets in the interior. At an open side only its own angular
coordinate remains nonzero, identifying the two descriptions exactly
by reflection. The resulting subspace carries its metric topology and
Borel structure, including the seam and its tangent directions.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

namespace Billiards.Polygon.Double

variable {n : ℕ} {Ω : Set ℂ} {a : Fin (n + 1) → ℝ}

/-- Open edges, excluding their endpoints. Distinct edges may share
vertices, but no interior point of one belongs to the closure of another. -/
structure Boundary (Ω : Set ℂ) (a : Fin (n + 1) → ℝ) where
  edge : Fin (n + 1) → Set ℂ
  nonempty : ∀ i, (edge i).Nonempty
  outside : ∀ i, Disjoint (edge i) (interior Ω)
  separate : ∀ i j, i ≠ j → Disjoint (edge i) (closure (edge j))

namespace Boundary

variable (B : Boundary Ω a) {i j : Fin (n + 1)} {z : ℂ}

/-- Distance to the complement of the interior. -/
def height (Ω : Set ℂ) (z : ℂ) : ℝ := Metric.infDist z (interior Ω)ᶜ

include B in
theorem height_pos (h : z ∈ interior Ω) : 0 < height Ω z := by
  obtain ⟨w, hw⟩ := B.nonempty 0
  have hne : (interior Ω)ᶜ.Nonempty :=
    ⟨w, fun hp => disjoint_left.mp (B.outside 0) hw hp⟩
  apply (Metric.infDist_pos_iff_notMem_closure hne).mp
  rw [isOpen_interior.isClosed_compl.closure_eq]
  exact fun hh => hh h

theorem height_zero (h : z ∈ B.edge i) : height Ω z = 0 :=
  Metric.infDist_zero_of_mem (fun hm => disjoint_left.mp (B.outside i) h hm)

/-- At side i the i-th weight survives while every other weight vanishes. -/
def weight (i : Fin (n + 1)) (z : ℂ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, Metric.infDist z (B.edge j)

theorem weight_pos (h : z ∈ B.edge i) : 0 < B.weight i z := by
  apply Finset.prod_pos
  intro j hj
  apply (Metric.infDist_pos_iff_notMem_closure (B.nonempty j)).mp
  exact fun hm => disjoint_left.mp (B.separate i j (Finset.mem_erase.mp hj).1.symm) h hm

theorem weight_zero (h : z ∈ B.edge i) (hne : i ≠ j) : B.weight j z = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    (Metric.infDist_zero_of_mem h)

theorem continuous_weight (i : Fin (n + 1)) : Continuous (B.weight i) :=
  continuous_finsetProd _ fun j _ => Metric.continuous_infDist_pt (B.edge j)

abbrev Ambient (n : ℕ) := ℂ × ℂ × ℝ × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)

/-- The last two blocks are the two readings of the unfolded angular data. -/
def positive (z : ℂ) (v : Direction) : Ambient n :=
  (z, height Ω z • velocity v, height Ω z, fun i => B.weight i z • velocity v,
    fun i => B.weight i z • velocity (reflect (a i) v))

def swap (p : Ambient n) : Ambient n :=
  (p.1, p.2.1, -p.2.2.1, p.2.2.2.2, p.2.2.2.1)

@[simp] theorem swap_swap (p : Ambient n) : swap (swap p) = p := by simp [swap]

theorem continuous_swap : Continuous (swap (n := n)) := by
  unfold swap
  fun_prop

theorem continuous_positive : Continuous (fun p : ℂ × Direction => B.positive p.1 p.2) := by
  have hh : Continuous (height Ω) := Metric.continuous_infDist_pt _
  have hv := PlaneChart.continuous_velocity
  exact continuous_fst.prodMk (((hh.comp continuous_fst).smul
    (hv.comp continuous_snd)).prodMk ((hh.comp continuous_fst).prodMk
    ((continuous_pi fun i => ((B.continuous_weight i).comp continuous_fst).smul
      (hv.comp continuous_snd)).prodMk
    (continuous_pi fun i => ((B.continuous_weight i).comp continuous_fst).smul
      (hv.comp ((continuous_const (y := twice (a i))).sub continuous_snd))))))

/-- The gluing relation, including directions tangent to an edge. -/
theorem glued (hz : z ∈ B.edge i) (v : Direction) :
    B.positive z v = swap (B.positive z (reflect (a i) v)) := by
  simp only [swap, positive, B.height_zero hz, zero_smul, neg_zero, Prod.mk.injEq,
    true_and]
  constructor <;> funext j <;> by_cases hj : i = j
  · subst j
    rw [reflect, reflect, sub_sub_cancel]
  · rw [B.weight_zero hz hj, zero_smul, zero_smul]
  · subst j
    rfl
  · rw [B.weight_zero hz hj, zero_smul, zero_smul]

theorem seam_injective (hz : z ∈ B.edge i) : Function.Injective (B.positive z) := by
  intro v w he
  apply velocity_injective
  apply smul_right_injective ℂ (B.weight_pos hz).ne'
  exact congrArg (fun p : Ambient n => p.2.2.2.1 i) he

theorem glued_iff (hz : z ∈ B.edge i) (v w : Direction) :
    B.positive z v = swap (B.positive z w) ↔ w = reflect (a i) v := by
  rw [B.glued hz v]
  exact ⟨fun h => (B.seam_injective hz ((Function.Involutive.injective swap_swap) h)).symm,
    fun h => by rw [h]⟩

def region : Set ℂ := interior Ω ∪ ⋃ i, B.edge i

/-- Metric subspace realizing the two open sheets and their shared seams. -/
abbrev State := {p : Ambient n // ∃ z ∈ B.region, ∃ v,
  p = B.positive z v ∨ p = swap (B.positive z v)}

def first (p : Phase Ω) : B.State :=
  ⟨B.positive p.1 p.2, p.1, .inl p.1.property, p.2, .inl rfl⟩

def deck (p : B.State) : B.State :=
  ⟨swap p.val, by
    obtain ⟨z, hz, v, h | h⟩ := p.property
    · exact ⟨z, hz, v, .inr (congrArg swap h)⟩
    · exact ⟨z, hz, v, .inl ((congrArg swap h).trans (swap_swap _))⟩⟩

theorem deck_involutive : Function.Involutive B.deck :=
  fun _ => Subtype.ext (swap_swap _)

theorem deck_continuous : Continuous B.deck :=
  (continuous_swap.comp continuous_subtype_val).subtype_mk _

theorem first_continuous : Continuous B.first :=
  (B.continuous_positive.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

def position (x : B.State) : ℂ := x.val.1

theorem position_continuous : Continuous B.position :=
  continuous_fst.comp continuous_subtype_val

/-- Exactly the states over points outside the interior are on seams. -/
def seam : Set B.State := B.position ⁻¹' (interior Ω)ᶜ

theorem seam_closed : IsClosed B.seam :=
  isOpen_interior.isClosed_compl.preimage B.position_continuous

private theorem angularEmbedding : MeasurableEmbedding velocity :=
  (PlaneChart.continuous_velocity.isClosedEmbedding velocity_injective).measurableEmbedding

variable (T : Table Ω)

/-- The interior coordinates recover the physical state. The measurable
extension on the null seam is unchanged by the deck symmetry. -/
def fold (x : B.State) : Phase Ω :=
  (T.inside (B.position x),
   angularEmbedding.invFun ((height Ω (B.position x))⁻¹ • x.val.2.1))

theorem fold_meas : Measurable (B.fold T) := by
  have hi : Measurable T.inside := measurable_id.dite measurable_const
    isOpen_interior.measurableSet
  have hp := B.position_continuous.measurable
  exact (hi.comp hp).prodMk (angularEmbedding.measurable_invFun.comp
    (((Metric.continuous_infDist_pt _).measurable.comp hp).inv.smul
      measurable_subtype_coe.snd.fst))

@[simp] theorem fold_deck (x : B.State) : B.fold T (B.deck x) = B.fold T x := rfl

@[simp] theorem fold_first (p : Phase Ω) : B.fold T (B.first p) = p := by
  have hh := B.height_pos p.1.property
  change (T.inside p.1, angularEmbedding.invFun
    ((height Ω p.1)⁻¹ • height Ω p.1 • velocity p.2)) = p
  rw [inv_smul_smul₀ hh.ne', angularEmbedding.leftInverse_invFun p.2]
  simp [Table.inside, p.1.property]

/-- Actual embeddings into the glued metric space, with the measure
defined by the uniformly weighted pushforwards in `Double`. -/
def sheets : Sheets Ω B.State where
  first := B.first
  second := B.deck ∘ B.first
  fold := B.fold T
  first_meas := B.first_continuous.measurable
  second_meas := (B.deck_continuous.comp B.first_continuous).measurable
  fold_meas := B.fold_meas T
  fold_first := B.fold_first T
  fold_second := B.fold_first T
  disjoint := by
    intro p q h
    have hs : height Ω p.1 = -height Ω q.1 :=
      congrArg (fun x : B.State => x.val.2.2.1) h
    exact (B.height_pos p.1.property).not_ge
      (hs.le.trans (neg_nonpos.mpr (B.height_pos q.1.property).le))

theorem first_off (p : Phase Ω) : (B.sheets T).first p ∉ B.seam :=
  fun h => h p.1.property

theorem second_off (p : Phase Ω) : (B.sheets T).second p ∉ B.seam :=
  fun h => h p.1.property

theorem seam_null : (B.sheets T).measure B.seam = 0 :=
  (B.sheets T).null_of_off_sheets B.seam_closed.measurableSet (B.first_off T) (B.second_off T)

/-- Distance to the vertices uses the actual base point, even at impact. -/
def radius (V : Set ℂ) (x : B.State) : ℝ := Metric.infDist (B.position x) V

theorem radius_continuous (V : Set ℂ) : Continuous (B.radius V) :=
  (Metric.continuous_infDist_pt V).comp B.position_continuous

theorem radius_ae (V : Set ℂ) : ∀ᵐ x ∂(B.sheets T).measure,
    Metric.infDist ((B.sheets T).fold x).1.val V = B.radius V x := by
  have hn : ∀ᵐ x ∂(B.sheets T).measure, x ∉ B.seam := by
    simpa [ae_iff] using B.seam_null T
  filter_upwards [hn] with x hx
  have hz : B.position x ∈ interior Ω := not_not.mp hx
  change Metric.infDist (T.inside (B.position x)).val V = _
  simp [Table.inside, hz, radius]

/-- The purely geometric part of a local launch symmetry. -/
def symmetry {r : B.State → ℝ} (L : Regular.Launch B.State r)
    (h : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), B.deck (L.step t x) = L.step t (B.deck x)) :
    L.Symmetry :=
  ⟨B.deck, B.deck_involutive, B.deck_continuous, h⟩

/-- The included open edge, parametrized by its developed tangent angle. -/
def onEdge (hz : z ∈ B.edge i) (v : Direction) : B.State :=
  ⟨B.positive z v, z, .inr (mem_iUnion.mpr ⟨i, hz⟩), v, .inl rfl⟩

theorem deck_onEdge (hz : z ∈ B.edge i) (v : Direction) :
    B.deck (B.onEdge hz v) = B.onEdge hz (reflect (a i) v) :=
  Subtype.ext ((congrArg swap (B.glued hz v)).trans (swap_swap _))

theorem mem_seam_iff (x : B.State) :
    x ∈ B.seam ↔ ∃ i z, ∃ hz : z ∈ B.edge i, ∃ v, x = B.onEdge hz v := by
  constructor
  · intro hx
    obtain ⟨z, hz, v, h | h⟩ := x.property
    · have he : B.position x = z := congrArg Prod.fst h
      have ho : z ∉ interior Ω := he ▸ (show B.position x ∉ interior Ω from hx)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz.resolve_left ho)
      exact ⟨i, z, hi, v, Subtype.ext h⟩
    · have he : B.position x = z := congrArg Prod.fst h
      have ho : z ∉ interior Ω := he ▸ (show B.position x ∉ interior Ω from hx)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz.resolve_left ho)
      exact ⟨i, z, hi, reflect (a i) v,
        (show x = B.deck (B.onEdge hi v) from Subtype.ext h).trans (B.deck_onEdge hi v)⟩
  · rintro ⟨i, _, hz, v, rfl⟩
    exact fun h => disjoint_left.mp (B.outside i) hz h

/-- An unfolded edge disk centered away from vertices. -/
structure Patch (B : Boundary Ω a) (i : Fin (n + 1)) extends Seam.Disk Ω (a i) where
  middle : ∀ z : ℂ, ‖z‖ < radius → z.im = 0 → Seam.frame (a i) center z ∈ B.edge i

namespace Patch

open scoped ComplexConjugate

variable {B} (P : B.Patch i)

abbrev Domain := {p : ℂ × Direction // ‖p.1‖ < P.radius}

private theorem in_region {w : ℂ} (hw : ‖w‖ < P.radius) (ht : 0 ≤ w.im) :
    Seam.frame (a i) P.center w ∈ B.region := by
  rcases ht.eq_or_lt with he | hp
  · exact .inr (mem_iUnion.mpr ⟨i, P.middle w hw he.symm⟩)
  · exact .inl ((P.half w hw).mpr hp)

/-- The two branches of the unfolded disk meet along their common diameter. -/
def chart (p : P.Domain) : B.State :=
  ⟨if 0 ≤ p.val.1.im then B.positive (Seam.frame (a i) P.center p.val.1) p.val.2
    else swap (B.positive (Seam.frame (a i) P.center (conj p.val.1))
      (reflect (a i) p.val.2)), by
    split_ifs with h
    · exact ⟨_, P.in_region p.property h, _, .inl rfl⟩
    · have hc : ‖conj p.val.1‖ < P.radius := by simpa using p.property
      have hn : 0 ≤ (conj p.val.1).im := by
        rw [Complex.conj_im]
        exact neg_nonneg.mpr (not_le.mp h).le
      exact ⟨_, P.in_region hc hn, _, .inr rfl⟩⟩

theorem continuous_chart : Continuous P.chart := by
  have hz : Continuous (fun p : P.Domain => p.val.1) := continuous_subtype_val.fst
  have hv : Continuous (fun p : P.Domain => p.val.2) := continuous_subtype_val.snd
  have hf : Continuous (Seam.frame (a i) P.center) := by unfold Seam.frame; fun_prop
  apply Continuous.subtype_mk
  refine Continuous.if_le
    (B.continuous_positive.comp ((hf.comp hz).prodMk hv))
    (continuous_swap.comp (B.continuous_positive.comp
      ((hf.comp (Complex.continuous_conj.comp hz)).prodMk
        ((continuous_const (y := twice (a i))).sub hv))))
    continuous_const (Complex.continuous_im.comp hz) ?_
  intro p h
  have hm := P.middle _ p.property h.symm
  have he : conj p.val.1 = p.val.1 := by
    apply Complex.ext <;> simp [← h]
  simpa only [Function.comp_apply, he, reflect] using B.glued hm p.val.2

theorem chart_represents (p : P.Domain) :
    P.toDisk.Represents (B.sheets T) T B.seam (P.chart p) p.val.1 p.val.2 := by
  let W := P.toDisk
  let D := B.sheets T
  refine ⟨p.property, ?_, ?_⟩
  · intro h
    have he : P.chart p = B.onEdge (P.middle _ p.property h) p.val.2 :=
      Subtype.ext (if_pos (le_of_eq h.symm))
    rw [he]
    exact (B.mem_seam_iff _).mpr ⟨_, _, _, _, rfl⟩
  · intro h
    rcases h.lt_or_gt with hn | hp
    · have hc : conj p.val.1 ∈ halfDisk W.radius :=
        ⟨by simpa using p.property, by rw [Complex.conj_im]; exact neg_pos.mpr hn⟩
      have he : W.edge.right (conj p.val.1) = Seam.frame (a i) P.center p.val.1 := by
        change reflectPoint (a i) P.center (velocity (a i : Direction) * conj p.val.1 +
          P.center) = _
        rw [reflectPoint_frame, starRingEnd_self_apply]
        rfl
      rw [← he, D.place_right T _ hc]
      have hi : W.edge.left (conj p.val.1) ∈ interior Ω :=
        (W.edge.left_mem _ hc).2
      apply Subtype.ext
      change (P.chart p).val = swap (B.positive (T.inside (W.edge.left (conj p.val.1))).val
        (reflect (a i) p.val.2))
      simp only [chart, if_neg hn.not_ge, Table.inside, dif_pos hi]
      rfl
    · have hc : p.val.1 ∈ halfDisk W.radius := ⟨p.property, hp⟩
      change P.chart p = D.place T W.edge (W.edge.left p.val.1, p.val.2)
      rw [D.place_left T _ hc]
      have hi : W.edge.left p.val.1 ∈ interior Ω := (W.edge.left_mem _ hc).2
      apply Subtype.ext
      change (P.chart p).val = B.positive (T.inside (W.edge.left p.val.1)).val p.val.2
      simp only [chart, if_pos hp.le, Table.inside, dif_pos hi]
      rfl

private theorem positive_eq {y w : ℂ} {v u : Direction} (hy : ‖y‖ < P.radius)
    (hp : 0 ≤ y.im)
    (he : B.positive (Seam.frame (a i) P.center y) v =
      B.positive (Seam.frame (a i) P.center w) u) : y = w ∧ v = u := by
  have h : Seam.frame (a i) P.center y = Seam.frame (a i) P.center w := congrArg Prod.fst he
  have hv : velocity (a i : Direction) ≠ 0 := norm_pos_iff.mp (by rw [norm_velocity]; exact one_pos)
  have hw := mul_left_cancel₀ hv (add_right_cancel h)
  subst w
  refine ⟨rfl, ?_⟩
  rcases hp.eq_or_lt with hm | hm
  · exact B.seam_injective (P.middle _ hy hm.symm) he
  · apply velocity_injective
    apply smul_right_injective ℂ (B.height_pos ((P.half y hy).mpr hm)).ne'
    exact congrArg (fun p : Ambient n => p.2.1) he

/-- In particular, the continuous parametrization does not identify
distinct tangent velocities or distinct points of the open disk. -/
theorem chart_injective : Function.Injective P.chart := by
  rintro ⟨⟨y, v⟩, hy⟩ ⟨⟨w, u⟩, hw⟩ he
  have h := congrArg Subtype.val he
  simp only [chart] at h
  change ‖y‖ < P.radius at hy
  change ‖w‖ < P.radius at hw
  have hneg (z : ℂ) (hz : ‖z‖ < P.radius) (hn : ¬ 0 ≤ z.im) :
      0 < height Ω (Seam.frame (a i) P.center (conj z)) :=
    B.height_pos ((P.half _ (by simpa using hz)).mpr
      (by rw [Complex.conj_im]; exact neg_pos.mpr (not_le.mp hn)))
  apply Subtype.ext
  split_ifs at h with h₁ h₂ h₂
  · obtain ⟨rfl, rfl⟩ := P.positive_eq hy h₁ h
    rfl
  · have hn : height Ω (Seam.frame (a i) P.center y) =
        -height Ω (Seam.frame (a i) P.center (conj w)) :=
      congrArg (fun p : Ambient n => p.2.2.1) h
    exact ((neg_neg_of_pos (hneg _ hw h₂)).not_ge (hn ▸ Metric.infDist_nonneg)).elim
  · have hn : height Ω (Seam.frame (a i) P.center w) =
        -height Ω (Seam.frame (a i) P.center (conj y)) :=
      congrArg (fun p : Ambient n => p.2.2.1) h.symm
    exact ((neg_neg_of_pos (hneg _ hy h₁)).not_ge (hn ▸ Metric.infDist_nonneg)).elim
  · obtain ⟨hc, hd⟩ := P.positive_eq (y := conj y) (by simpa using hy)
      (by rw [Complex.conj_im]; exact (neg_pos.mpr (not_le.mp h₁)).le)
      ((Function.Involutive.injective swap_swap) h)
    have hyw : y = w := by simpa using congrArg (starRingEnd ℂ) hc
    have hvu : v = u := by simpa [reflect] using hd
    exact Prod.ext hyw hvu

/-- Every developed line staying inside this chart supplies the seam
part of the local straight-flight hypothesis. -/
theorem straight {γ : ℝ → B.State} {U : Set ℝ} (ho : IsOpen U) (hz : 0 ∈ U)
    (z : ℂ) (v : Direction)
    (hu : ∀ t ∈ U, ‖Seam.line (a i) z v t‖ < P.radius)
    (h : ∀ t (ht : t ∈ U), γ t = P.chart ⟨(Seam.line (a i) z v t, v), hu t ht⟩) :
    Seam.StraightAt (B.sheets T) T B.seam a γ := by
  refine ⟨U, ho, hz, .inr ⟨i, P.toDisk, z, v, ?_⟩⟩
  intro t ht
  rw [h t ht]
  exact P.chart_represents T _

end Patch

open Regular

variable {V : Set ℂ} {R κ τ : ℝ} [Fact (0 < τ)] {β : Fin n → ℝ}
    {U : Fourier.Action τ (Lp ℂ 2 (B.sheets T).measure)}
    (L : Launch B.State (B.radius V))
    (hc : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), B.deck (L.step t x) = L.step t (B.deck x))
    (control : L.Control (B.sheets T).measure) (G : Disks Ω a R)

/-- The analytic atlas on this realization uses the folding of the
continued local flight, with its explicit deck involution. -/
def atlas := (B.sheets T).diskAtlas T G ((B.sheets T).intertwine L
  (B.symmetry L hc) (fun _ => rfl) (B.fold_deck T) control)

/-- Specialize the launch criterion to the glued metric model. The
measure, seam, symmetry, and vertex radius are constructed above. -/
theorem criterion (hf : V.Finite) (hne : V.Nonempty) (hκ : 0 ≤ κ)
    (hs : ∀ x, Seam.StraightAt (B.sheets T) T B.seam a (fun t => L.step t x))
    (M : ∀ d : Koopman.Dynamics (B.sheets T).measure L.flow,
      Smoothing (d.flow 0) (Cutoff.projection (B.sheets T).measure
        (B.radius_continuous V).measurable κ) 0 U)
    (h₁ : ∀ d, (B.atlas T L hc control G).sheet.OrientedCore (M d).core)
    (h₂ : ∀ d i, ((B.atlas T L hc control G).side i).OrientedCore (M d).core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) ((B.sheets T).billiard L) Prod.snd a β := by
  letI := (B.sheets T).probability_of_table T
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : MeasurableSpace.CountablyGenerated B.State := inferInstance
  haveI : SecondCountableTopology (Lp ℂ 2 (B.sheets T).measure) := inferInstance
  exact (B.sheets T).criterion_of_launch T L (B.symmetry L hc) (fun _ => rfl)
    (B.fold_deck T) control G (B.radius_continuous V).measurable hf hne
    ((B.radius_ae T V).mono fun _ h => h.le) hκ B.seam_closed.measurableSet
    (B.first_off T) (B.second_off T) hs M h₁ h₂ hturn

end Boundary
end Billiards.Polygon.Double
