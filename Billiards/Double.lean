import Billiards.Overlap

/-!
# The two sheets and the unfolded polygon charts

The double carries half the physical Liouville measure on each sheet.
Its measurable model uses a Boolean sheet index and the opposite angular
orientation on the second sheet. The construction also works with two
interior embeddings into a glued ambient space, allowing its topology
to retain the seams when discussing continuous trajectories.
-/

noncomputable section
open scoped Classical
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

namespace Billiards.Polygon.Double

variable {Ω W : Set ℂ} {X : Type*} [MeasurableSpace X]
    {n : ℕ} {a : Fin (n + 1) → ℝ}

/-- Two copies of the physical interior, parametrized by physical angle.
The ambient space may also contain seam points. -/
structure Sheets (Ω : Set ℂ) (X : Type*) [MeasurableSpace X] where
  first : Phase Ω → X
  second : Phase Ω → X
  fold : X → Phase Ω
  first_meas : Measurable first
  second_meas : Measurable second
  fold_meas : Measurable fold
  fold_first : ∀ p, fold (first p) = p
  fold_second : ∀ p, fold (second p) = p
  disjoint : ∀ p q, first p ≠ second q

/-- The opposite orientation changes the sign of the angular coordinate. -/
def opposite (p : Phase Ω) : Phase Ω := (p.1, -p.2)

theorem opposite_meas : Measurable (opposite (Ω := Ω)) :=
  measurable_fst.prodMk measurable_snd.neg

@[simp] theorem opposite_opposite (p : Phase Ω) : opposite (opposite p) = p := by
  simp [opposite]

/-- A measurable realization of the two open sheets. -/
def copies (Ω : Set ℂ) : Sheets Ω (Bool × Phase Ω) where
  first p := (false, p)
  second p := (true, opposite p)
  fold x := if x.1 then opposite x.2 else x.2
  first_meas := measurable_const.prodMk measurable_id
  second_meas := measurable_const.prodMk opposite_meas
  fold_meas := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (opposite_meas.comp measurable_snd) measurable_snd
  fold_first _ := rfl
  fold_second p := opposite_opposite p
  disjoint _ _ := by simp

namespace Sheets

variable (D : Sheets Ω X)

/-- Each copy receives exactly half the mass. -/
def measure : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • ((phaseProbability Ω).map D.first + (phaseProbability Ω).map D.second)

theorem preserve : MeasurePreserving D.fold D.measure (phaseProbability Ω) := by
  refine ⟨D.fold_meas, ?_⟩
  have hl : D.fold ∘ D.first = id := funext D.fold_first
  have hr : D.fold ∘ D.second = id := funext D.fold_second
  rw [measure, Measure.map_smul, Measure.map_add _ _ D.fold_meas,
    Measure.map_map D.fold_meas D.first_meas, Measure.map_map D.fold_meas D.second_meas,
    hl, hr, Measure.map_id, smul_add, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

theorem probability [IsProbabilityMeasure (phaseProbability Ω)] :
    IsProbabilityMeasure D.measure := by
  constructor
  simpa using D.preserve.measure_preimage MeasurableSet.univ.nullMeasurableSet

theorem first_qmp : Measure.QuasiMeasurePreserving D.first (phaseProbability Ω) D.measure :=
  ⟨D.first_meas, (Measure.absolutelyContinuous_of_le (fun _ => le_self_add)).trans
    (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (by norm_num)))⟩

theorem second_qmp : Measure.QuasiMeasurePreserving D.second (phaseProbability Ω) D.measure :=
  ⟨D.second_meas, (Measure.absolutelyContinuous_of_le (fun _ => le_add_self)).trans
    (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (by norm_num)))⟩

theorem null_of_off_sheets {M : Set X} (hm : MeasurableSet M)
    (hl : ∀ p, D.first p ∉ M) (hr : ∀ p, D.second p ∉ M) : D.measure M = 0 := by
  have he₁ : D.first ⁻¹' M = ∅ := Set.eq_empty_of_forall_notMem hl
  have he₂ : D.second ⁻¹' M = ∅ := Set.eq_empty_of_forall_notMem hr
  rw [measure, Measure.smul_apply, Measure.add_apply, Measure.map_apply D.first_meas hm,
    Measure.map_apply D.second_meas hm, he₁, he₂]
  simp

variable {φ : ℝ → Phase Ω → Phase Ω} {ψ : ℝ → X → X}

/-- Only the time intertwining remains to be supplied by the dynamics. -/
def folding (h : ∀ t, ∀ᵐ x ∂D.measure, D.fold (ψ t x) = φ t (D.fold x)) :
    Folding D.measure (phaseProbability Ω) ψ φ :=
  ⟨D.fold, D.preserve, h⟩

end Sheets

/-- Geometric hypotheses on the physical interior. -/
structure Table (Ω : Set ℂ) : Prop where
  bounded : Bornology.IsBounded Ω
  connected : IsConnected (interior Ω)

/-- Raw coordinate volume on a planar region. -/
def raw (U : Set ℂ) : Measure (ℂ × Direction) := (volume.restrict U).prod volume

def embed : Phase Ω → ℂ × Direction := Prod.map Subtype.val id

theorem embed_meas : Measurable (embed (Ω := Ω)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- Normalization factor for one physical copy in planar coordinates. -/
def density (Ω : Set ℂ) : ℝ≥0∞ :=
  (volume (interior Ω))⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹

namespace Table

variable (T : Table Ω)
include T

theorem density_ne_zero : density Ω ≠ 0 :=
  mul_ne_zero (ENNReal.inv_ne_zero.mpr (T.bounded.subset interior_subset).measure_lt_top.ne)
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

theorem density_ne_top : density Ω ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (isOpen_interior.measure_ne_zero volume T.connected.nonempty))
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr circlePeriod.out).ne')

theorem map_embed : (phaseProbability Ω).map embed = density Ω • raw (interior Ω) := by
  letI := Polytope.positionProbability_probability T.connected.nonempty T.bounded
  rw [phaseProbability, embed,
    ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id, Measure.map_id,
    Polytope.positionProbability, Measure.map_smul,
    (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).map_comap,
    Subtype.range_val, Measure.prod_smul_left, angleProbability,
    Measure.prod_smul_right, smul_smul]
  rfl

/-- The extension off the interior is immaterial for chart integrals. -/
def inside (z : ℂ) : ↥(interior Ω) :=
  if h : z ∈ interior Ω then ⟨z, h⟩ else
    ⟨T.connected.nonempty.choose, T.connected.nonempty.choose_spec⟩

def project (p : ℂ × Direction) : Phase Ω := (T.inside p.1, p.2)

theorem project_meas : Measurable T.project := by
  have hi : Measurable T.inside := measurable_id.dite measurable_const
    isOpen_interior.measurableSet
  exact (hi.comp measurable_fst).prodMk measurable_snd

@[simp] theorem project_embed (p : Phase Ω) : T.project (embed p) = p := by
  simp [project, inside, embed, p.1.property]

theorem map_project : (raw (interior Ω)).map T.project = (density Ω)⁻¹ • phaseProbability Ω := by
  have he := congrArg (fun μ : Measure (ℂ × Direction) => μ.map T.project) T.map_embed
  rw [Measure.map_map T.project_meas embed_meas,
    show T.project ∘ embed = id from funext T.project_embed, Measure.map_id,
    Measure.map_smul] at he
  rw [he, smul_smul, ENNReal.inv_mul_cancel T.density_ne_zero T.density_ne_top, one_smul]

end Table

/-- Reading the second copy with the opposite angular orientation leaves
its normalized phase volume unchanged. -/
theorem opposite_preserving (T : Table Ω) :
    MeasurePreserving opposite (phaseProbability Ω) (phaseProbability Ω) := by
  have hv : MeasurePreserving (fun v : Direction => -v) volume volume := by
    have he : (fun v : Direction => -v) = reflect 0 := by
      funext v
      simp [reflect, twice]
    rw [he]
    exact reflect_preserving 0
  have hn : MeasurePreserving (fun v : Direction => -v) angleProbability angleProbability :=
    ⟨hv.measurable, by rw [angleProbability, Measure.map_smul, hv.map_eq]⟩
  letI := Polytope.positionProbability_probability T.connected.nonempty T.bounded
  exact (MeasurePreserving.id _).prod hn

/-- In the Boolean realization the orientation convention disappears
from the measure, leaving the uniform mixture of the two identical laws. -/
theorem copies_measure (T : Table Ω) :
    (copies Ω).measure = (2 : ℝ≥0∞)⁻¹ •
      ((phaseProbability Ω).map (Prod.mk false) + (phaseProbability Ω).map (Prod.mk true)) := by
  have he : (copies Ω).second = Prod.mk true ∘ opposite := rfl
  have ht : Measurable (Prod.mk true : Phase Ω → Bool × Phase Ω) :=
    measurable_const.prodMk measurable_id
  rw [Sheets.measure, he, ← Measure.map_map ht opposite_meas, (opposite_preserving T).map_eq]
  rfl

theorem Sheets.probability_of_table (D : Sheets Ω X) (T : Table Ω) :
    IsProbabilityMeasure D.measure := by
  letI := phase_probability T.connected.nonempty T.bounded
  exact D.probability

/-- Reflection across the line through `w` of heading `b`. -/
def reflectPoint (b : ℝ) (w z : ℂ) : ℂ :=
  velocity (twice b) * conj (z - w) + w

theorem reflectPoint_preserving (b : ℝ) (w : ℂ) :
    MeasurePreserving (reflectPoint b w) volume volume := by
  have h : MeasurePreserving (fun z : ℂ => z - w) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-w)
  exact (Cone.Overlap.rigid_preserving (twice b) w).comp (Complex.conjLIE.measurePreserving.comp h)

@[simp] theorem reflectPoint_twice (b : ℝ) (w z : ℂ) :
    reflectPoint b w (reflectPoint b w z) = z := by
  rw [reflectPoint, reflectPoint, add_sub_cancel_right, map_mul, starRingEnd_self_apply,
    ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_velocity]
  simp

/-- A measurable angular sample over a planar subset almost surely has
position in that subset. -/
theorem raw_mem {U : Set ℂ} (hu : MeasurableSet U) : ∀ᵐ p ∂raw U, p.1 ∈ U :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hu)

/-- The reference patch `W` is carried rigidly into the first half of U.
Its reflected copy is in the other half. The final condition permits the
seam itself as an exceptional planar null set. -/
structure Edge (Ω W : Set ℂ) (b : ℝ) where
  U : Set ℂ
  isOpen : IsOpen U
  connected : IsConnected U
  center : ℂ
  left_mem : ∀ z ∈ W, velocity (b : Direction) * z + center ∈ U ∩ interior Ω
  right_mem : ∀ z ∈ W,
    reflectPoint b center (velocity (b : Direction) * z + center) ∈ U \ interior Ω
  reflected : ∀ᵐ z ∂volume, z ∈ U \ interior Ω → reflectPoint b center z ∈ interior Ω

namespace Edge

variable {b : ℝ} (E : Edge Ω W b)

def left (z : ℂ) := velocity (b : Direction) * z + E.center
def right (z : ℂ) := reflectPoint b E.center (E.left z)

theorem left_preserving : MeasurePreserving E.left volume volume :=
  Cone.Overlap.rigid_preserving _ _

theorem right_preserving : MeasurePreserving E.right volume volume :=
  (reflectPoint_preserving b E.center).comp E.left_preserving

/-- The local reflection acts on both position and velocity. -/
def change (p : ℂ × Direction) : ℂ × Direction :=
  (reflectPoint b E.center p.1, reflect b p.2)

theorem change_meas : Measurable E.change :=
  ((reflectPoint_preserving b E.center).measurable.comp measurable_fst).prodMk
    ((reflect_preserving b).measurable.comp measurable_snd)

theorem map_change : (raw (E.U \ interior Ω)).map E.change ≤ raw (interior Ω) := by
  have h := ((reflectPoint_preserving b E.center).restrict_preimage
    (isOpen_interior (s := Ω)).measurableSet).prod (reflect_preserving b)
  refine le_trans (Measure.map_mono ?_ E.change_meas) h.map_eq.le
  exact Measure.prod_mono (Measure.restrict_mono_ae E.reflected) le_rfl

end Edge

namespace Sheets

variable (D : Sheets Ω X) (T : Table Ω)

/-- The coordinate cost of a single sheet is twice area times circumference. -/
def cost (Ω : Set ℂ) : ℝ≥0∞ := (density Ω)⁻¹ * 2

theorem cost_eq :
    cost Ω • D.measure = (density Ω)⁻¹ • (phaseProbability Ω).map D.first +
      (density Ω)⁻¹ • (phaseProbability Ω).map D.second := by
  rw [cost, measure, smul_smul, ENNReal.mul_inv_cancel_right (by norm_num) (by norm_num),
    smul_add]

def front (p : ℂ × Direction) := D.first (T.project p)
def back (p : ℂ × Direction) := D.second (T.project p)

theorem front_meas : Measurable (D.front T) := D.first_meas.comp T.project_meas
theorem back_meas : Measurable (D.back T) := D.second_meas.comp T.project_meas

theorem map_front :
    (raw (interior Ω)).map (D.front T) = (density Ω)⁻¹ • (phaseProbability Ω).map D.first := by
  change (raw _).map (D.first ∘ T.project) = _
  rw [← Measure.map_map D.first_meas T.project_meas, T.map_project, Measure.map_smul]

theorem map_back :
    (raw (interior Ω)).map (D.back T) = (density Ω)⁻¹ • (phaseProbability Ω).map D.second := by
  change (raw _).map (D.second ∘ T.project) = _
  rw [← Measure.map_map D.second_meas T.project_meas, T.map_project, Measure.map_smul]

/-- The chart covering the first open sheet. -/
def sheet : PlaneChart D.measure where
  U := interior Ω
  isOpen := isOpen_interior
  connected := T.connected
  place := D.front T
  measurable := D.front_meas T
  c := cost Ω
  pos := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr T.density_ne_top) (by norm_num))
  finite := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr T.density_ne_zero) (by norm_num)
  bound := by
    rw [D.cost_eq, ← D.map_front T]
    exact fun _ => le_self_add

variable {b : ℝ} (E : Edge Ω W b)

/-- On the second side of an unfolded disk, reflect the point and the
direction before using the second embedding. -/
def place (p : ℂ × Direction) :=
  if p.1 ∈ interior Ω then D.front T p else D.back T (E.change p)

theorem place_meas : Measurable (D.place T E) :=
  Measurable.ite (measurable_fst isOpen_interior.measurableSet)
    (D.front_meas T) ((D.back_meas T).comp E.change_meas)

theorem place_bound : (raw E.U).map (D.place T E) ≤ cost Ω • D.measure := by
  have hsplit : raw E.U = raw (E.U ∩ interior Ω) + raw (E.U \ interior Ω) := by
    rw [raw, raw, raw, ← Measure.add_prod,
      Measure.restrict_inter_add_sdiff E.U isOpen_interior.measurableSet]
  have hl : D.place T E =ᵐ[raw (E.U ∩ interior Ω)] D.front T := by
    filter_upwards [raw_mem (E.isOpen.measurableSet.inter isOpen_interior.measurableSet)]
      with p hp
    exact if_pos hp.2
  have hr : D.place T E =ᵐ[raw (E.U \ interior Ω)] D.back T ∘ E.change := by
    filter_upwards [raw_mem (E.isOpen.measurableSet.diff isOpen_interior.measurableSet)]
      with p hp
    exact if_neg hp.2
  rw [hsplit, Measure.map_add _ _ (D.place_meas T E), Measure.map_congr hl,
    Measure.map_congr hr, ← Measure.map_map (D.back_meas T) E.change_meas, D.cost_eq,
    ← D.map_front T, ← D.map_back T]
  exact add_le_add (Measure.map_mono
    (Measure.prod_mono (Measure.restrict_mono inter_subset_right le_rfl) le_rfl)
      (D.front_meas T)) (Measure.map_mono E.map_change (D.back_meas T))

def side : PlaneChart D.measure where
  U := E.U
  isOpen := E.isOpen
  connected := E.connected
  place := D.place T E
  measurable := D.place_meas T E
  c := cost Ω
  pos := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr T.density_ne_top) (by norm_num))
  finite := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr T.density_ne_zero) (by norm_num)
  bound := D.place_bound T E

theorem first_param : Measure.QuasiMeasurePreserving embed (phaseProbability Ω) (D.sheet T).phase :=
  ⟨embed_meas, by rw [T.map_embed]; exact Measure.smul_absolutelyContinuous⟩

private theorem patch_qmp {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume)
    (hm : MapsTo f W E.U) :
    Measure.QuasiMeasurePreserving (fun p => (f p.1, p.2)) (raw W) (D.side T E).phase :=
  ((hf.restrict_preimage E.isOpen.measurableSet).prod
    (MeasurePreserving.id volume)).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le (Measure.prod_mono
        (Measure.restrict_mono hm le_rfl) le_rfl))

theorem left_param :
    Measure.QuasiMeasurePreserving (fun p => (E.left p.1, p.2)) (raw W) (D.side T E).phase :=
  D.patch_qmp T E E.left_preserving (fun _ hz => (E.left_mem _ hz).1)

theorem right_param :
    Measure.QuasiMeasurePreserving (fun p => (E.right p.1, p.2)) (raw W) (D.side T E).phase :=
  D.patch_qmp T E E.right_preserving (fun _ hz => (E.right_mem _ hz).1)

theorem place_left {z : ℂ} (hz : z ∈ W) (v : Direction) :
    D.place T E (E.left z, v) = D.first (T.inside (E.left z), v) :=
  if_pos (E.left_mem z hz).2

theorem place_right {z : ℂ} (hz : z ∈ W) (v : Direction) :
    D.place T E (E.right z, v) = D.second (T.inside (E.left z), reflect b v) := by
  have he : E.right z ∉ interior Ω := (E.right_mem z hz).2
  simp only [place, if_neg he]
  simp only [back, Table.project, Edge.change, Edge.right, reflectPoint_twice]

variable {φ : ℝ → Phase Ω → Phase Ω} {ψ : ℝ → X → X}
    (h : ∀ t, ∀ᵐ x ∂D.measure, D.fold (ψ t x) = φ t (D.fold x))
    (hW : MeasurableSet W) (edges : ∀ i, Edge Ω W (a i))

/-- The two halves of every edge chart use the same angular variable
before folding. All null-set and reflection identities are derived. -/
def charts : Charts (D.folding h) (volume.restrict W) Prod.snd a where
  first := D.first
  first_qmp := D.first_qmp
  section_ae := Eventually.of_forall D.fold_first
  left i p := D.place T (edges i) ((edges i).left p.1, p.2)
  right i p := D.place T (edges i) ((edges i).right p.1, p.2)
  left_qmp i := (D.side T (edges i)).qmp.comp (D.left_param T (edges i))
  right_qmp i := (D.side T (edges i)).qmp.comp (D.right_param T (edges i))
  left_angle i := by
    filter_upwards [raw_mem hW] with p hp
    change (D.fold (D.place T (edges i) ((edges i).left p.1, p.2))).2 = _
    rw [D.place_left T _ hp, D.fold_first]
  right_angle i := by
    filter_upwards [raw_mem hW] with p hp
    change (D.fold (D.place T (edges i) ((edges i).right p.1, p.2))).2 = _
    rw [D.place_right T _ hp, D.fold_second]

/-- The first sheet and the connected unfolded disks realize the atlas
used by the polygonal packet tests. -/
def atlas : (D.charts T h hW edges).Atlas where
  sheet := D.sheet T
  side i := D.side T (edges i)
  first := {
    coord := fun p => p.1.val
    qmp := D.first_param T
    place_eq := Eventually.of_forall fun p => congrArg D.first (T.project_embed p) }
  left i := {
    coord := fun p => (edges i).left p.1
    qmp := D.left_param T (edges i)
    place_eq := Eventually.of_forall fun _ => rfl }
  right i := {
    coord := fun p => (edges i).right p.1
    qmp := D.right_param T (edges i)
    place_eq := Eventually.of_forall fun _ => rfl }

end Sheets

/-- Common parameter patch for all sides. -/
def halfDisk (R : ℝ) : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}

theorem halfDisk_open (R : ℝ) : IsOpen (halfDisk R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem halfDisk_positive {R : ℝ} (hR : 0 < R) : 0 < volume (halfDisk R) := by
  refine (halfDisk_open R).measure_pos volume ?_
  refine ⟨(R / 2) • Complex.I, ?_⟩
  constructor
  · rw [norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  · simpa [Complex.real_smul] using half_pos hR

theorem reflectPoint_frame (b : ℝ) (w z : ℂ) :
    reflectPoint b w (velocity (b : Direction) * z + w) =
      velocity (b : Direction) * conj z + w := by
  have h : velocity (twice b) = velocity (b : Direction) * velocity (b : Direction) := by
    rw [twice, velocity_coe, velocity_coe]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Real.cos_two_mul', Real.sin_two_mul] <;> ring
  rw [reflectPoint, h, add_sub_cancel_right, map_mul, ← mul_assoc,
    mul_assoc (velocity (b : Direction)) (velocity (b : Direction)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_velocity]
  simp

private theorem im_ne_zero : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  have h : LinearMap.ker Complex.imLm ≠ ⊤ := by
    intro he
    have hi : Complex.I ∈ LinearMap.ker Complex.imLm := he.symm ▸ Submodule.mem_top
    change Complex.I.im = 0 at hi
    simp at hi
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_submodule volume _ h

/-- One ordinary half-plane test in a disk centered on an open side yields
all the overlap and area assumptions. A common radius can be used at the
finitely many chosen centers. -/
def Edge.ofDisk {b R : ℝ} {w : ℂ} (hR : 0 < R)
    (hh : ∀ z : ℂ, ‖z‖ < R →
      (velocity (b : Direction) * z + w ∈ interior Ω ↔ 0 < z.im)) :
    Edge Ω (halfDisk R) b where
  U := Metric.ball w R
  isOpen := Metric.isOpen_ball
  connected := Metric.isConnected_ball hR
  center := w
  left_mem := by
    intro z hz
    refine ⟨?_, (hh z hz.1).mpr hz.2⟩
    simpa [Metric.mem_ball, dist_eq_norm_sub, norm_mul, norm_velocity] using hz.1
  right_mem := by
    intro z hz
    rw [reflectPoint_frame]
    have hc : ‖conj z‖ < R := by simpa using hz.1
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm_sub, norm_mul, norm_velocity] using hz.1
    · rw [hh _ hc, Complex.conj_im]
      exact not_lt_of_ge (neg_nonpos.mpr hz.2.le)
  reflected := by
    let f := fun z : ℂ => velocity (b : Direction) * z + w
    have hm := Cone.Overlap.rigid_preserving (b : Direction) w
    have he : volume.map f = volume := hm.map_eq
    rw [← he]
    refine (ae_map_iff hm.measurable.aemeasurable ?_).mpr ?_
    · exact MeasurableSet.imp (Metric.isOpen_ball.measurableSet.diff
        isOpen_interior.measurableSet)
        ((reflectPoint_preserving b w).measurable isOpen_interior.measurableSet)
    filter_upwards [im_ne_zero] with z hz h
    have hnorm : ‖z‖ < R := by
      simpa [f, Metric.mem_ball, dist_eq_norm_sub, norm_mul, norm_velocity] using h.1
    have hn : z.im < 0 := lt_of_le_of_ne (not_lt.mp fun hp => h.2 ((hh _ hnorm).mpr hp)) hz
    change reflectPoint b w (velocity (b : Direction) * z + w) ∈ interior Ω
    rw [reflectPoint_frame, hh _ (by simpa using hnorm), Complex.conj_im]
    exact neg_pos.mpr hn

/-- A common disk radius and a point on each open side. The angular
parameter is oriented so that the interior is on the left. -/
structure Disks (Ω : Set ℂ) (a : Fin (n + 1) → ℝ) (R : ℝ) where
  radius : 0 < R
  center : Fin (n + 1) → ℂ
  half_plane : ∀ i, ∀ z : ℂ, ‖z‖ < R →
    (velocity (a i : Direction) * z + center i ∈ interior Ω ↔ 0 < z.im)

variable {R : ℝ}

/-- The finitely many edge neighborhoods may initially have different radii. -/
theorem Disks.of_local (h : ∀ i, ∃ (w : ℂ) (s : ℝ), 0 < s ∧
    ∀ z : ℂ, ‖z‖ < s → (velocity (a i : Direction) * z + w ∈ interior Ω ↔ 0 < z.im)) :
    ∃ R, Nonempty (Disks Ω a R) := by
  choose w s hs hh using h
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  exact ⟨s j, ⟨hs j, w, fun i z hz => hh i z (hz.trans_le (hj i (Finset.mem_univ i)))⟩⟩

def Disks.edge (G : Disks Ω a R) (i : Fin (n + 1)) : Edge Ω (halfDisk R) (a i) :=
  Edge.ofDisk G.radius (G.half_plane i)

namespace Sheets

open Regular

variable (D : Sheets Ω X) (T : Table Ω) (G : Disks Ω a R)
    {φ : ℝ → Phase Ω → Phase Ω} {ψ : ℝ → X → X}
    (h : ∀ t, ∀ᵐ x ∂D.measure, D.fold (ψ t x) = φ t (D.fold x))

/-- The explicit sheet and edge atlas under the local half-plane hypothesis. -/
def diskAtlas : (D.charts T h (halfDisk_open R).measurableSet G.edge).Atlas :=
  D.atlas T h (halfDisk_open R).measurableSet G.edge

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsFiniteMeasure D.measure]
    [D.measure.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 D.measure)]
    {test : ℕ → AngleL2} {r : X → ℝ} {C L : ℝ} {M : Set X} {β : Fin n → ℝ}

/-- The conditional polygon theorem with the folding, the physical
projection, both chart halves, and their volume bounds constructed
from the two embeddings and ordinary half-plane disks. -/
theorem criterion (F : LocalFlow D.measure ψ r) (hc : QuadraticTubes D.measure r C)
    (hL : 0 ≤ L) (ho : ∀ᵐ x ∂D.measure, x ∈ F.complete → Continuous fun t => ψ t x)
    (hcalc : ∀ ω, Calculus ((F.dynamics_of_complete hc ho).flow ω)
      (Cutoff.projection D.measure F.radius L) ω)
    (hm : ∀ t, Measurable (φ t)) (hM : MeasurableSet M)
    (hl : ∀ p, D.first p ∉ M) (hr : ∀ p, D.second p ∉ M)
    (hU : Itineraries.Unfolding F M (Prod.snd ∘ D.fold) (fun u i => reflect (a i) u))
    (hd : DenseRange test)
    (ht : (D.diskAtlas T G h).PacketTests (F.analysis hc hL ho hcalc 0) test)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) φ Prod.snd a β := by
  letI : NeZero (volume.restrict (halfDisk R)) :=
    ⟨fun he => (halfDisk_positive G.radius).ne' (Measure.restrict_eq_zero.mp he)⟩
  exact phase_criterion F hc hL ho hcalc T.connected.nonempty T.bounded
    (D.diskAtlas T G h) hm (D.null_of_off_sheets hM hl hr) hU hd ht hturn

end Sheets

end Billiards.Polygon.Double
