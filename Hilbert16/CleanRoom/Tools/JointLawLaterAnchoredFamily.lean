import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawLaterRetunedGeometry
/-! # A controlled family with its tuning anchors moved to its working anchors

Each member keeps its ordinary test, its working anchor, its rooms, its determinations and the constants of its
geometry; its free path moves its tuning anchor to its working anchor, with the free amplitudes scaled so that the free
marks keep their values. The family keeps its threshold when every comparison is clock-free or the anchor clock: the
clock is read later on the moved paths, so readiness on a moved path is readiness on the old one. Positive jets at most
one modulus on the whole forward range serve every window about the new anchors, and the entering bands start one
backstep before the new anchors.
Source: `02-flags.tex:288–336,429–487,793–834`; `03-separation.tex:91–112,1092–1103,1380–1392`;
`04-calculus.tex:46–77,660–664`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter Set
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The path of a member starts before its working anchor. -/
theorem PacketTest.start_lt_working (T : PacketTest F n b R) : T.path.start < T.workingAnchor :=
  T.path.anchor_after_start.trans_le T.working_anchor_after_tuning

/-- A member with its tuning anchor moved to its working anchor, at least two past the origin: the same ordinary test,
working anchor, rooms, determinations and constants. Source: `02-flags.tex:288–336,793–834`;
`03-separation.tex:78–112,1092–1103`. -/
def PacketTest.retuneLater (T : PacketTest F n b R) (rules : FollowsFreeRules T.path) (far : 2 ≤ T.workingAnchor) :
    PacketTest F n b R where
  path := T.path.retuneFree T.workingAnchor T.start_lt_working
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := le_refl T.workingAnchor
  geometry := T.geometry.retuneLater rules T.workingAnchor T.start_lt_working T.working_anchor_after_tuning far
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

namespace PacketTest

variable (T : PacketTest F n b R) (rules : FollowsFreeRules T.path) (far : 2 ≤ T.workingAnchor)

theorem retuneLater_anchor : (T.retuneLater rules far).path.anchor = T.workingAnchor := rfl

theorem retuneLater_workingAnchor : (T.retuneLater rules far).workingAnchor = T.workingAnchor := rfl

theorem retuneLater_ordinary : (T.retuneLater rules far).ordinary = T.ordinary := rfl

theorem retuneLater_referenceLog : (T.retuneLater rules far).path.referenceLog = T.path.referenceLog := rfl

theorem retuneLater_freeLog : (T.retuneLater rules far).path.freeLog = T.path.freeLog := rfl

theorem retuneLater_start : (T.retuneLater rules far).path.start = T.path.start := rfl

theorem retuneLater_domain : (T.retuneLater rules far).path.domain = T.path.domain := rfl

theorem retuneLater_room : (T.retuneLater rules far).geometry.room = T.geometry.room := rfl

theorem retuneLater_commonStart : (T.retuneLater rules far).geometry.commonStart = T.geometry.commonStart := rfl

theorem retuneLater_constant : (T.retuneLater rules far).geometry.constant = T.geometry.constant := rfl

theorem retuneLater_logarithm (sign : Bool) (j : Fin m) :
    ((T.retuneLater rules far).geometry.determination sign j).logarithm = (T.geometry.determination sign j).logarithm :=
  rfl

theorem retuneLater_background (sign : Bool) (j : Fin m) :
    ((T.retuneLater rules far).geometry.determination sign j).background =
      (T.geometry.determination sign j).background :=
  rfl

/-- Moving the tuning anchor later raises the entering exceptional constants. -/
theorem enteringExceptional_le_retuneLater (j : Fin m) :
    T.path.enteringExceptional j ≤ (T.retuneLater rules far).path.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs
  · exact T.path.exceptional_le_retuneFree _ _ T.working_anchor_after_tuning _
  · exact le_rfl

end PacketTest

/-- The uncapped exceptional constants are nonnegative. -/
theorem FreePath.exceptional_nonneg' (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  unfold FreePath.exceptional
  split
  · norm_num
  · rename_i x hx
    have := P.uncapped_positive i x hx
    exact Real.log_nonneg (by linarith)

/-- The entering exceptional constants are nonnegative. -/
theorem FreePath.enteringExceptional_nonneg' (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split
  · exact P.exceptional_nonneg' _
  · exact le_rfl

/-- The own band scale has nonnegative real part on its room, by the retained buffer. -/
theorem AngularGeometry.scale_re_nonneg {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) : 0 ≤ ((G.determination sign j).scale j z).re := by
  have href := G.reference_positive sign j j z.re hz.1
  have hpos : 0 < P.scale j z.re / (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact (hpos.trans_le (G.retained_buffer sign j j z le_rfl hz)).le

/-- On a path moved to a later tuning anchor, a comparison which is clock-free or the anchor clock is at most its value
on the old path. -/
theorem RateExpression.eval_retuneLater_le (T : PacketTest F n b R) (rules : FollowsFreeRules T.path)
    (far : 2 ≤ T.workingAnchor) {e : RateExpression m} (clock : e.ClockFree ∨ e = RateExpression.sinceAnchor) (u : ℝ) :
    e.eval (T.retuneLater rules far).path u ≤ e.eval T.path u := by
  rcases clock with free | rfl
  · exact (e.eval_eq_of_clockFree (P := (T.retuneLater rules far).path) (Q := T.path) free rfl u).le
  · change u - T.workingAnchor ≤ u - T.path.anchor
    linarith [T.working_anchor_after_tuning]

/-- An expression with its anchor clock moved by a constant. -/
def RateExpression.shiftClock (c : ℝ) : RateExpression m → RateExpression m
  | .constant x => .constant x
  | .logarithm j => .logarithm j
  | .scale j => .scale j
  | .speed j => .speed j
  | .add a d => .add (RateExpression.shiftClock c a) (RateExpression.shiftClock c d)
  | .mul a d => .mul (RateExpression.shiftClock c a) (RateExpression.shiftClock c d)
  | .inv a => .inv (RateExpression.shiftClock c a)
  | .exp a => .exp (RateExpression.shiftClock c a)
  | .log a => .log (RateExpression.shiftClock c a)
  | .sinceAnchor => .add .sinceAnchor (.constant c)

/-- On a path with the same reference logarithms, the clock moved by the difference of the anchors reads the old
values. -/
theorem RateExpression.eval_shiftClock {P Q : FreePath F} (same : Q.referenceLog = P.referenceLog) (e : RateExpression m)
    (u : ℝ) : (e.shiftClock (Q.anchor - P.anchor)).eval Q u = e.eval P u := by
  induction e with
  | constant x => rfl
  | logarithm j => simp only [RateExpression.shiftClock, RateExpression.eval, same]
  | scale j => simp only [RateExpression.shiftClock, RateExpression.eval, FreePath.scale, same]
  | speed j => simp only [RateExpression.shiftClock, RateExpression.eval, FreePath.rate, same]
  | add a d ha hd => simp only [RateExpression.shiftClock, RateExpression.eval, ha, hd]
  | mul a d ha hd => simp only [RateExpression.shiftClock, RateExpression.eval, ha, hd]
  | inv a ha => simp only [RateExpression.shiftClock, RateExpression.eval, ha]
  | exp a ha => simp only [RateExpression.shiftClock, RateExpression.eval, ha]
  | log a ha => simp only [RateExpression.shiftClock, RateExpression.eval, ha]
  | sinceAnchor =>
      simp only [RateExpression.shiftClock, RateExpression.eval]
      ring

/-- A threshold with its anchor clock moved by a constant. -/
def RateThreshold.shiftClock (H : RateThreshold m) (c : ℝ) : RateThreshold m :=
  ⟨H.comparisons.map fun e => (e.1.shiftClock c, e.2)⟩

/-- On a path with the same reference logarithms, the threshold with the clock moved by the difference of the anchors is
ready where the old one is ready on the old path. -/
theorem RateThreshold.ready_shiftClock {P Q : FreePath F} (same : Q.referenceLog = P.referenceLog) (H : RateThreshold m)
    (u : ℝ) : (H.shiftClock (Q.anchor - P.anchor)).Ready Q u ↔ H.Ready P u := by
  constructor
  · intro ready e held
    have h := ready (e.1.shiftClock (Q.anchor - P.anchor), e.2) (List.mem_map.mpr ⟨e, held, rfl⟩)
    rwa [RateExpression.eval_shiftClock same] at h
  · intro ready e held
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp held
    change d.2 ≤ (d.1.shiftClock (Q.anchor - P.anchor)).eval Q u
    rw [RateExpression.eval_shiftClock same]
    exact ready d hd

/-- An evaluation along a member carried to the member with its tuning anchor moved to its working anchor: the same
raws, backgrounds, logarithms and cutoffs, and the coverage threshold with its clock moved by the shift of the anchor.
Source: `03-separation.tex:91–147,1380–1392`; `04-calculus.tex:46–77,95–109,141–158`. -/
def PacketEvaluation.retuneLater {Tag : Type} {C : PacketCore Tag F n b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (rules : FollowsFreeRules T.path) (far : 2 ≤ T.workingAnchor) :
    PacketEvaluation C (T.retuneLater rules far) :=
  { E with
    coverageThreshold := E.coverageThreshold.shiftClock (T.workingAnchor - T.path.anchor)
    coverage_ready := E.coverage_ready.mono fun u ready =>
      (RateThreshold.ready_shiftClock (P := T.path) (Q := (T.retuneLater rules far).path) rfl _ u).mpr ready
    requested_band := fun sign j α listed => by
      refine (PacketTest.admittedRegion_mono (T := T) (U := T.retuneLater rules far) (fun _ h => h) le_rfl
        (fun u ready => ?_)).trans (E.requested_band sign j α listed)
      exact (RateThreshold.ready_shiftClock (P := T.path) (Q := (T.retuneLater rules far).path) rfl _ u).mp ready
    requested_domains := fun v used owned => by
      have h := E.requested_domains v used owned
      have sub : (T.retuneLater rules far).admittedRegion
          (E.coverageThreshold.shiftClock (T.workingAnchor - T.path.anchor)) v.sign v.owner v.region ⊆
            T.admittedRegion E.coverageThreshold v.sign v.owner v.region :=
        PacketTest.admittedRegion_mono (fun _ h => h) le_rfl fun u ready =>
          (RateThreshold.ready_shiftClock (P := T.path) (Q := (T.retuneLater rules far).path) rfl _ u).mp ready
      dsimp only at h ⊢
      revert h
      cases v.backgroundNode <;> exact fun h => sub.trans h }

/-- A controlled family with the tuning anchors of its members moved to their working anchors, at least two past the
origin. The family keeps its threshold, whose comparisons are clock-free or the anchor clock, and its constants; the
small jets on every window come from one modulus of the positive jets on the whole forward range; the entering bands
start one backstep before the new anchors.
Source: `02-flags.tex:288–336,429–487,793–834`; `03-separation.tex:91–112,1092–1103,1380–1392`;
`04-calculus.tex:46–77,660–664`. -/
def ControlledPacketTests.retuneLater (A : ControlledPacketTests F b R ι) (far : ∀ i, 2 ≤ (A.test i).workingAnchor)
    (clock : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (μ : VanishingModulus)
    (slow : ∀ i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ, (A.test i).workingAnchor - R.backstep ≤ u →
      ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u) :
    ControlledPacketTests F b R ι where
  test i := (A.test i).retuneLater (A.free_rules i) (far i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  startFloor := R.backstep
  start_floor i sign j _ := by
    change (A.test i).workingAnchor - R.backstep ≤ ((A.test i).geometry.room sign j).start
    rw [(A.test i).geometry.common_start sign j, (A.test i).geometry_backstep]
  anchorFloor := A.anchorFloor
  anchor_floor i := (A.anchor_floor i).trans (A.test i).working_anchor_after_tuning
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules i := (A.free_rules i).retuneFree _ _
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets _ := μ
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge i e held := by
    rcases clock e held with free | clockE
    · exact (A.comparisons_diverge i e held).congr fun u =>
        e.1.eval_eq_of_clockFree (P := (A.test i).path)
          (Q := ((A.test i).retuneLater (A.free_rules i) (far i)).path) free rfl u
    · have h : Tendsto (fun u : ℝ => u + -(A.test i).workingAnchor) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      refine h.congr fun u => ?_
      rw [clockE]
      change u + -(A.test i).workingAnchor = u - (A.test i).workingAnchor
      ring
  ordinary_jet_bound := A.ordinary_jet_bound
  positive_jet_small _ i j a positive high u _ cut _ := slow i j a positive high u cut
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound := A.background_bound
  geometry_bound := A.geometry_bound
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  individual_return := A.individual_return
  ordinary_room_growth := by
    obtain ⟨K, grow⟩ := A.ordinary_room_growth
    refine ⟨max K 0, fun i sign j z room cut ready => ?_⟩
    have old : A.threshold.Ready (A.test i).path z.re := fun e held =>
      (ready e held).trans (RateExpression.eval_retuneLater_le (A.test i) (A.free_rules i) (far i) (clock e held) z.re)
    have g := grow i sign j z room cut old
    have s0 := (A.test i).geometry.scale_re_nonneg room
    have x0 := (A.test i).path.enteringExceptional_nonneg' j
    have xle := (A.test i).enteringExceptional_le_retuneLater (A.free_rules i) (far i) j
    change _ ≤ max K 0 * ((((A.test i).geometry.determination sign j).scale j z).re +
      ((A.test i).retuneLater (A.free_rules i) (far i)).path.enteringExceptional j)
    calc Real.log (max 1 ‖deriv (A.test i).ordinary.value z‖)
        ≤ K * ((((A.test i).geometry.determination sign j).scale j z).re +
            (A.test i).path.enteringExceptional j) := g
      _ ≤ max K 0 * ((((A.test i).geometry.determination sign j).scale j z).re +
            (A.test i).path.enteringExceptional j) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max K 0 * ((((A.test i).geometry.determination sign j).scale j z).re +
            ((A.test i).retuneLater (A.free_rules i) (far i)).path.enteringExceptional j) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  ordinary_room_drift := A.ordinary_room_drift
  ordinary_derivative_taylor := A.ordinary_derivative_taylor

namespace ControlledPacketTests

variable (A : ControlledPacketTests F b R ι) (far : ∀ i, 2 ≤ (A.test i).workingAnchor)
  (clock : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
  (μ : VanishingModulus)
  (slow : ∀ i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ, (A.test i).workingAnchor - R.backstep ≤ u →
      ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u)

theorem retuneLater_test (i : ι) :
    (A.retuneLater far clock μ slow).test i = (A.test i).retuneLater (A.free_rules i) (far i) := rfl

/-- The moved members have their tuning anchors at their working anchors. -/
theorem retuneLater_anchored (i : ι) :
    ((A.retuneLater far clock μ slow).test i).path.anchor = ((A.retuneLater far clock μ slow).test i).workingAnchor :=
  rfl

theorem retuneLater_threshold : (A.retuneLater far clock μ slow).threshold = A.threshold := rfl

/-- Readiness on a moved path is readiness on the old path. -/
theorem retuneLater_ready {i : ι} {u : ℝ} (ready : A.threshold.Ready ((A.retuneLater far clock μ slow).test i).path u) :
    A.threshold.Ready (A.test i).path u := fun e held =>
  (ready e held).trans (RateExpression.eval_retuneLater_le (A.test i) (A.free_rules i) (far i) (clock e held) u)

end ControlledPacketTests

#print axioms PacketTest.retuneLater
#print axioms PacketTest.enteringExceptional_le_retuneLater
#print axioms AngularGeometry.scale_re_nonneg
#print axioms RateExpression.eval_retuneLater_le
#print axioms ControlledPacketTests.retuneLater
#print axioms ControlledPacketTests.retuneLater_ready
#print axioms RateExpression.eval_shiftClock
#print axioms RateThreshold.ready_shiftClock
#print axioms PacketEvaluation.retuneLater

end Hilbert16.Blueprint
