import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorReply
import Hilbert16.CleanRoom.Calculus.GoodContourPhaseTransfer
import Hilbert16.CleanRoom.Calculus.ReservedWindowRetainedComparisons
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowReadingRecut
/-! # The prepared successor on a retained bounded window -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open Hilbert16.FramePolynomial
open scoped Topology
open private clock_diverges from Hilbert16.CleanRoom.Tools.JointLawChartRebase
open private logarithm_of_same_determination from Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {R : PacketRequest m n k b}

set_option maxHeartbeats 4500000 in
/-- Move the admitted continuation to a common later anchor and read
the selected answer at its literal cut. The joined contours, source
bounds and old numerical comparisons follow this same family.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:42–77,95–158,223–241`. -/
theorem selected_window_successor_withReference
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) (a' : P.Answer)
    (old : SelectedHistoryFamily (P.windowHistoryStates first paid joins service regime within below).availability 2 R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    {B : ControlledPacketTests F b (P.admission a') ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (B.test i)} {delay power : ℝ}
    (L : LaterWindowTracked V near O box R.retainedJoins old.family (fun i => (old.evaluation i).flag) delay power B seed)
    (lower : 2 < power) (high : power ≤ V.power)
    {shift : ℝ} (delayed : delay ≤ shift) (paidBack : (P.admission a').backstep - R.backstep ≤ shift) :
    let H₀ := P.windowHistoryStates first paid joins service regime within below
    ∃ Z : SelectedHistoryFamily H₀.availability 2 (P.working a'),
      Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase Z.family ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family O box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧
        (Z.family.test i).geometry.sideWeight = (B.test i).geometry.sideWeight ∧
        (Z.family.test i).geometry.epsilon = (B.test i).geometry.epsilon) ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((old.family.test i).geometry.room sign j).domain) ∧ SelectedRateEstimates Z growth ∧
      (∀ i, (Z.history i).answer = a') ∧
      ∃ source : ControlledPacketTests F b (P.admission a') ℕ,
        Z.family = P.reading a' source ∧ source.InAngularRooms ∧ V.carrier.Carries source := by
  let H₀ := P.windowHistoryStates first paid joins service regime within below
  let W := P.working a'
  let fit := refines_replyReference W (P.reserve_nonnegative a')
  have readingBack : W.backstep - R.backstep ≤ shift :=
    (sub_le_sub_right fit.2.2.2.2.2.2.2.2.2.2.1 _).trans paidBack
  let anchor (i : ℕ) : ℝ := (old.family.test i).workingAnchor + shift
  let H : RateThreshold m := ⟨(RateExpression.sinceAnchor, 0) :: old.family.threshold.comparisons⟩
  obtain ⟨earlier, flags, trackedEarlier, angularEarlier, taylorEarlier, earlierThreshold, phase, earlierCut⟩ := L.tracked.exists_restarted L.angular L.taylor seed anchor
    (fun i => (L.tests.anchors i).trans (add_le_add_right delayed _)) H (fun i e used => by
      rcases List.mem_cons.mp used with rfl | kept
      · exact clock_diverges _
      · rw [L.path i]
        exact old.family.comparisons_diverge i e kept)
  let A := P.reading a' earlier
  have threshold : A.threshold = ⟨H.comparisons ++ B.threshold.comparisons⟩ := earlierThreshold
  have liftAt (i : ℕ) : (flags i).lift = (old.evaluation i).lift :=
    (earlierCut i).1.trans (L.tests.lifts i)
  have cut (i : ℕ) :
      PacketTestStartRestriction ((P.reading a' B).test i) (A.test i) (anchor i - W.backstep) (anchor i) :=
    (earlierCut i).2.on_weaker_request fit ((L.tests.anchors i).trans (add_le_add_right delayed _))
  have path (i : ℕ) : (A.test i).path = (old.family.test i).path := (earlierCut i).2.path.trans (L.path i)
  have laterCut (i : ℕ) : (earlier.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart :=
    (earlier.test i).commonStart_le_weakenCut fit
  have startB (i : ℕ) : (B.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    refine le_trans ?_ (laterCut i)
    rw [(earlierCut i).2.start, (B.test i).geometry_backstep]
    exact sub_le_sub_right ((L.tests.anchors i).trans (add_le_add_right delayed _)) _
  have startOld (i : ℕ) : (old.family.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    refine le_trans ?_ (laterCut i)
    rw [(earlierCut i).2.start, (old.family.test i).geometry_backstep]
    dsimp only [anchor]
    linarith
  have powers (i : ℕ) : (earlier.test i).geometry.sidePower = power :=
    (earlierCut i).2.sidePower.trans (L.side_power i)
  let readingSeed (i : ℕ) := weakenFlag (flags i) fit
  have marked (i : ℕ) : (readingSeed i).lift = V.mark (earlier.test i).path.freeLog := by
    change (flags i).lift = _
    rw [liftAt i, show (earlier.test i).path = (old.family.test i).path from path i]
    exact held.lifts i
  obtain ⟨E, rateBounds, tracked, own, grows, far⟩ :=
    WindowTrackedPath.exists_evaluation_atAdmission P a' trackedEarlier angularEarlier taylorEarlier lower high powers readingSeed marked
  have TA : WindowTrackedPath V near A O box :=
    trackedEarlier.of_later (fun _ => rfl) trackedEarlier.ordinary (fun i => by
      simpa only [(earlier.test i).geometry_backstep, (A.test i).geometry_backstep]
        using laterCut i)
  have phaseA : UniformHorizontalPhase A :=
    uniformHorizontalPhase_of_restriction (phase L.phase)
      (fun i sign j z here => (earlier.test i).weaken_domain_subset fit here)
      (fun _ => rfl) (fun _ _ _ _ _ => rfl)
  let bounds := RateFamily.bounds rateBounds
  obtain ⟨controls⟩ := familyControls_of_angular tracked.angular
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
    rw [(cut q).anchor] at past
    dsimp only [anchor] at past
    linarith only [readingBack, below, past]
  let Z : SelectedHistoryFamily H₀.availability 2 W :=
    { family := A
      evaluation := E
      bounds := bounds
      history q :=
        (⟨a', A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q),
          (tracked.member q).members⟩ : PreparedTrackedState near P)
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := forward
      clock_split := fun e used => by
        rcases named e used with clock | ⟨t, member, same⟩
        · exact Or.inr clock
        · rw [same]
          exact old.clock_split t member
      controls := controls
      anchors_far := (tendsto_atTop_add_const_right _ shift old.anchors_far).congr fun q => (cut q).anchor.symm
      rate := fun q j u past => by
        rw [path q]
        exact old.rate q j u ((startOld q).trans_lt past) }
  have carried : V.carrier.Carries earlier := V.carrier_carries.mpr
    ⟨trackedEarlier.rulesTo, fun i => (powers i).le.trans high, trackedEarlier.references, taylorEarlier⟩
  refine ⟨Z, fun q => ⟨bounds.reindex fun _ => q, rfl⟩, Eventually.of_forall fun q => ?_, fun q => ⟨?_, (cut q).anchor, ?_,
    fun sign j here => ⟨?_, fun u past _ => ?_, fun z here' _ => ?_⟩⟩, fun e used => ?_, ?_, phaseA,
    ⟨RateFamily.losses rateBounds, rateBounds.threshold, far, fun _ _ h => h.2.2⟩, ?_, TA, tracked,
    fun i => ⟨((cut i).sidePower).trans (L.side_power i), (cut i).sideWeight, (cut i).epsilon⟩,
    (fun q sign j z here => ?_), ⟨rateBounds, rfl, grows⟩, fun _ => rfl,
    ⟨earlier, rfl, angularEarlier, carried⟩⟩
  · change (A.test q).workingAnchor - W.backstep - 2 ≤ (A.test q).geometry.commonStart
    rw [(A.test q).geometry_backstep]
    linarith
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := L.tests.path q
    change SamePacketPath (old.family.test q) (earlier.test q)
    unfold SamePacketPath
    rw [(earlierCut q).2.path, (earlierCut q).2.ordinary]
    exact ⟨s1, s2, s3, s4, s5, s6⟩
  · exact (own q).trans (liftAt q)
  · change (A.test q).geometry.epsilon j = _
    rw [(cut q).epsilon]
    exact L.tests.angles q j here
  · change ((A.test q).geometry.room sign j).start < u at past
    change ((A.test q).geometry.room sign j).good u = _
    rw [((cut q).rooms sign j).2.1]
    exact L.tests.contours q sign j here u
      ((startB q).trans_lt (((A.test q).geometry.common_start sign j).symm.trans_lt past))
  · change z ∈ ((A.test q).geometry.room sign j).collar at here'
    rw [(cut q).collars sign j] at here'
    exact L.collars q sign j here ((B.test q).weaken_collar_subset fit here'.1)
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
    rw [(cut q).domains sign j] at here
    exact L.rooms q sign j ((B.test q).weaken_domain_subset fit here.1)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
