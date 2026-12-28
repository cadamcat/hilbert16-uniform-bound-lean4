import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowLater
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ScalarRateReply
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedLater
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.RequestRooms.AngularRooms
/-! # The selected successor reply on a bounded strip

The scalar reply at the later cut keeps the strip, marks and the
numerical growth estimates of the selected tests.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:46–77,95–158,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R : PacketRequest m n k b}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- Advance the cut on the same bounded strip, adding the chosen
comparisons to the later test. -/
theorem WindowTrackedPath.exists_restarted {A : ControlledPacketTests F b R ℕ} {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    (T : WindowTrackedPath V near A O box) (angular : A.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder))
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (anchor : ℕ → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ anchor i)
    (H : RateThreshold m) (diverge : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop) :
    ∃ (B : ControlledPacketTests F b R ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      WindowTrackedPath V near B O box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B R.taylorOrder) ∧
        B.threshold = ⟨H.comparisons ++ A.threshold.comparisons⟩ ∧ (UniformHorizontalPhase A → UniformHorizontalPhase B) ∧
        ∀ i, (seed i).lift = (E i).lift ∧
          PacketTestStartRestriction (A.test i) (B.test i) (anchor i - R.backstep) (anchor i) := by
  obtain ⟨D, seed, inside, control, read, same⟩ := contextTests_reanchor_at_order A angular E taylor anchor later
  have moved : WindowTrackedPath V near D.family O box := T.of_later (fun i => (D.tests i).path)
    (fun i => (D.tests i).ordinary.trans (T.ordinary i)) fun i => by
      rw [(D.tests i).anchor]
      exact sub_le_sub_right (later i) _
  refine ⟨withComparisons D.family H fun i e used => by rw [(D.tests i).path]; exact diverge i e used, seed,
    { moved.toWindowTrackedPathRays with explicit := moved.explicit }, inside, control, ?_, fun phase => ?_, fun i => ⟨(same i).1, D.tests i⟩⟩
  · change (⟨H.comparisons ++ D.family.threshold.comparisons⟩ : RateThreshold m) = _
    rw [read.threshold]
  · exact uniformHorizontalPhase_of_restriction (A := A) phase read.domains (fun i => by
      change (D.family.test i).path.referenceLog = _
      rw [(D.tests i).path]) read.logarithm

namespace OwnAnswers

variable {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀} {within : P.FirstRoomsIn S}

open private clock_diverges from Hilbert16.CleanRoom.Tools.JointLawChartRebase

set_option maxHeartbeats 3500000 in
/-- Evaluate the actual later tests with the original retained
comparisons, the rate-only view of the new bounds and the stored answer of each history. -/
theorem selected_window_successor_on_later_tests_withAnswer
    (a' : P.answers.Answer)
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    {B : ControlledPacketTests F b (P.answers.working a') ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (B.test i)} {delay power : ℝ}
    (L : LaterWindowTracked V near O box R.retainedJoins old.family (fun i => (old.evaluation i).flag) delay power B seed)
    (lower : 2 < power) (high : power ≤ V.power)
    {shift : ℝ} (delayed : delay ≤ shift) (paidBack : (P.answers.working a').backstep - R.backstep ≤ shift) :
    ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply (P.windowTrackedHistories S regime within).rate
      (P.answers.working a'),
      Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase Z.family ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family O box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧
        (Z.family.test i).geometry.sideWeight = (B.test i).geometry.sideWeight ∧
        (Z.family.test i).geometry.epsilon = (B.test i).geometry.epsilon) ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((old.family.test i).geometry.room sign j).domain) ∧ SelectedRateEstimates Z growth ∧
      ∀ i, (Z.history i).answer = a' := by
  let W := P.answers.working a'
  let anchor (i : ℕ) : ℝ := (old.family.test i).workingAnchor + shift
  let H : RateThreshold m := ⟨(RateExpression.sinceAnchor, 0) :: old.family.threshold.comparisons⟩
  obtain ⟨A, flags, TA, angularA, taylorA, threshold, phase, cut⟩ := L.tracked.exists_restarted L.angular L.taylor seed anchor
    (fun i => (L.tests.anchors i).trans (add_le_add_right delayed _)) H (fun i e used => by
      rcases List.mem_cons.mp used with rfl | kept
      · exact clock_diverges _
      · rw [L.path i]
        exact old.family.comparisons_diverge i e kept)
  have path (i : ℕ) : (A.test i).path = (old.family.test i).path := (cut i).2.path.trans (L.path i)
  have lifts (i : ℕ) : (flags i).lift = (old.evaluation i).lift := (cut i).1.trans (L.tests.lifts i)
  have startB (i : ℕ) : (B.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(cut i).2.start, (B.test i).geometry_backstep]
    exact sub_le_sub_right ((L.tests.anchors i).trans (add_le_add_right delayed _)) _
  have startOld (i : ℕ) : (old.family.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(cut i).2.start, (old.family.test i).geometry_backstep]
    dsimp only [anchor]
    linarith
  have powers (i : ℕ) : (A.test i).geometry.sidePower = power := (cut i).2.sidePower.trans (L.side_power i)
  have carried : V.carrier.Carries (RateFamily.rateFamily A) := V.carrier_carries.mpr
    ⟨TA.rulesTo, fun i => (powers i).trans_le high, TA.references, taylorA⟩
  obtain ⟨E, rateBounds, own, grows, far⟩ :=
    ScalarAnswers.exists_evaluation_on_carried_rates P.answers a' angularA carried flags
  have tracked : WindowTrackedFamily V near growth A E :=
    ⟨⟨O, box, TA.whole, TA.references, TA.compact, TA.inside, TA.range, TA.ordinary, TA.started, TA.slow⟩,
      TA.explicit, angularA, taylorA, (fun i => by rw [own i, lifts i, path i]; exact held.lifts i),
      ⟨power, lower, high, powers⟩, fun R fit => RateFamily.growth (grows R fit)⟩
  let bounds := RateFamily.bounds rateBounds
  obtain ⟨controls⟩ := familyControls_of_angular angularA
  have named : ∀ e ∈ A.threshold.comparisons, e.1 = RateExpression.sinceAnchor ∨
      ∃ t ∈ old.family.threshold.comparisons, e.1 = t.1 := by
    intro e used
    rw [threshold] at used
    rcases List.mem_append.mp used with mine | rate
    · rcases List.mem_cons.mp mine with rfl | kept
      · exact Or.inl rfl
      · exact Or.inr ⟨e, kept, rfl⟩
    · have one : CommonFar old.family ⟨[e]⟩ := fun d here => by
        rw [List.mem_singleton.mp here]
        exact L.rates e rate
      exact Or.inr (one.expressions e (List.mem_singleton.mpr rfl))
  have forward : A.UniformClockFreeThresholds := by
    intro G clockFree names s below
    obtain ⟨N, ready⟩ := old.forward G clockFree (fun e used => by
      obtain ⟨t, member, same⟩ := names e used
      rcases named t member with clock | ⟨d, kept, equal⟩
      · have free := clockFree e used
        rw [same, clock] at free
        exact free.elim
      · exact ⟨d, kept, same.trans equal⟩) (R.backstep + 1) le_rfl
    refine ⟨N, fun q late u past => ?_⟩
    rw [path q]
    refine ready q late u ?_
    rw [(cut q).2.anchor] at past
    dsimp only [anchor] at past
    linarith
  let Z := selectWindowTracked S regime within a' bounds tracked forward (fun e used => by
      rcases named e used with clock | ⟨t, member, same⟩
      · exact Or.inr clock
      · rw [same]
        exact old.clock_split t member) controls
    ((tendsto_atTop_add_const_right _ shift old.anchors_far).congr fun q => (cut q).2.anchor.symm)
    (fun q j u past => by
      rw [path q]
      exact old.rate q j u ((startOld q).trans_lt past))
  refine ⟨Z, fun q => ⟨bounds.reindex fun _ => q, rfl⟩, Eventually.of_forall fun q => ?_, fun q => ⟨?_, (cut q).2.anchor, ?_,
    fun sign j here => ⟨?_, fun u past _ => ?_, fun z here' _ => ?_⟩⟩, fun e used => ?_, ?_, phase L.phase, ⟨a', rfl, tracked⟩,
    ⟨RateFamily.losses rateBounds, rateBounds.threshold, far, fun _ _ h => h.2.2⟩, ?_, TA, tracked,
    fun i => ⟨((cut i).2.sidePower).trans (L.side_power i), (cut i).2.sideWeight, (cut i).2.epsilon⟩,
    (fun q sign j z here => ?_), ⟨rateBounds, rfl, grows⟩, fun _ => rfl⟩
  · change (A.test q).workingAnchor - W.backstep - 2 ≤ (A.test q).geometry.commonStart
    rw [(A.test q).geometry_backstep]
    linarith
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := L.tests.path q
    change SamePacketPath (old.family.test q) (A.test q)
    unfold SamePacketPath
    rw [(cut q).2.path, (cut q).2.ordinary]
    exact ⟨s1, s2, s3, s4, s5, s6⟩
  · exact (own q).trans (lifts q)
  · change (A.test q).geometry.epsilon j = _
    rw [(cut q).2.epsilon]
    exact L.tests.angles q j here
  · change ((A.test q).geometry.room sign j).start < u at past
    change ((A.test q).geometry.room sign j).good u = _
    rw [((cut q).2.rooms sign j).2.1]
    exact L.tests.contours q sign j here u
      ((startB q).trans_lt (((A.test q).geometry.common_start sign j).symm.trans_lt past))
  · change z ∈ ((A.test q).geometry.room sign j).collar at here'
    rw [(cut q).2.collars sign j] at here'
    exact L.collars q sign j here here'.1
  · refine ⟨e, ?_, rfl⟩
    change e ∈ A.threshold.comparisons
    rw [threshold]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ used)
  · refine ⟨(RateExpression.sinceAnchor, 0), ?_, rfl⟩
    change _ ∈ A.threshold.comparisons
    rw [threshold]
    exact List.mem_append_left _ List.mem_cons_self
  · intro oldClock
    change ClockValuesAtMost A.threshold 0
    intro e used isClock
    rw [threshold] at used
    rcases List.mem_append.mp used with keep | rates
    · rcases List.mem_cons.mp keep with rfl | keep
      · exact le_rfl
      · exact oldClock e keep isClock
    · have free := L.rates.clockFree e rates
      rw [isClock] at free
      exact free.elim
  · change z ∈ ((A.test q).geometry.room sign j).domain at here
    rw [(cut q).2.domains sign j] at here
    exact L.rooms q sign j here.1

/-- The selected later tests provide the continuation on the old paths
with the same retained comparisons. -/
theorem selected_window_successor_on_later_tests
    (a' : P.answers.Answer)
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    {B : ControlledPacketTests F b (P.answers.working a') ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (B.test i)} {delay power : ℝ}
    (L : LaterWindowTracked V near O box R.retainedJoins old.family (fun i => (old.evaluation i).flag) delay power B seed)
    (lower : 2 < power) (high : power ≤ V.power)
    {shift : ℝ} (delayed : delay ≤ shift) (paidBack : (P.answers.working a').backstep - R.backstep ≤ shift) :
    ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply (P.windowTrackedHistories S regime within).rate
      (P.answers.working a'),
      Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase Z.family ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family O box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧
        (Z.family.test i).geometry.sideWeight = (B.test i).geometry.sideWeight ∧
        (Z.family.test i).geometry.epsilon = (B.test i).geometry.epsilon) ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((old.family.test i).geometry.room sign j).domain) ∧ SelectedRateEstimates Z growth := by
  obtain ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, estimates, clocks, path, tracked,
    angles, rooms, rates, _⟩ :=
    selected_window_successor_on_later_tests_withAnswer a' old held L lower high delayed paidBack
  exact ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, estimates, clocks, path, tracked,
    angles, rooms, rates⟩


#print axioms selected_window_successor_on_later_tests_withAnswer
#print axioms selected_window_successor_on_later_tests

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
