import Hilbert16.Blueprint.PacketBounds
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
/-! # The prepared successor on a retained bounded window -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open Hilbert16.FramePolynomial Hilbert16.CleanRoom.RateFamily
open scoped Topology
open private clock_diverges from Hilbert16.CleanRoom.Tools.JointLawChartRebase

open private logarithm_of_same_determination from Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {R : PacketRequest m n k b}

/-- The measured contours needed to restart the selected reply on one
common working cut. Each old join keeps its contour and collar. -/
structure LaterWindowAtSelectedContours (V : ServedChart C) (near : Set (ComplexSpace n))
    (O : StripTests n b ℕ) (box : Set (ComplexSpace n)) (joins : Finset (Fin m))
    (A : ControlledPacketTests F b R ℕ) (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (delay power : ℝ) {W : PacketRequest m n k b} (B : ControlledPacketTests F b W ℕ)
    (seed : ∀ i, PacketFlagEvaluation C (B.test i)) : Prop where
  tests : LaterTests joins A E B seed delay
  tracked : WindowTrackedPath V near B O box
  angular : B.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl B W.taylorOrder)
  rates : CommonFar B B.threshold
  phase : UniformGoodContourPhase B
  path : ∀ i, (B.test i).path = (A.test i).path
  side_power : ∀ i, (B.test i).geometry.sidePower = power
  collars : ∀ i sign j, j ∈ joins → ((B.test i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar

set_option maxHeartbeats 4500000 in
/-- Read the selected answer at a common later working cut. The old held
contours and collars are kept, regardless of the angles at fresh joins.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:42–77,95–158,223–241`. -/
theorem selected_window_successor_with_source_property_withRecording
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    {rate : ℝ} (a' : P.Answer)
    (record : SelectedHistoryFamily availability rate (P.working a') → Prop)
    (register : PreparedWindowRecording P near a' record)
    (old : SelectedHistoryFamily availability rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    {B : ControlledPacketTests F b (P.admission a') ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (B.test i)} {delay power : ℝ}
    (L : LaterWindowAtSelectedContours V near O box R.retainedJoins old.family (fun i => (old.evaluation i).flag) delay power B seed)
    (lower : 2 < power) (high : power ≤ V.power)
    {shift : ℝ} (delayed : delay ≤ shift) (paidBack : (P.admission a').backstep - R.backstep ≤ shift)
    {ε : Fin m → ℝ} (angles : ∀ i, (B.test i).geometry.epsilon = ε)
    {source join : ℝ}
    (property : ∀ {Q : PacketRequest m n k b} {T : ControlledPacketTests F b Q ℕ}
      {E : ∀ i, PacketEvaluation C (T.test i)}, UniformPacketBounds T E → Prop)
    (readSources : ∀ (T : ControlledPacketTests F b (P.admission a') ℕ),
      WindowTrackedPath V near T O box → T.InAngularRooms →
      Nonempty (OrdinaryTaylorControl T (P.admission a').taylorOrder) →
      (∀ i, (T.test i).geometry.sidePower = power) →
      ∀ flags : ∀ i, PacketFlagEvaluation C ((P.reading a' T).test i),
      (∀ i, (flags i).lift = V.mark (T.test i).path.freeLog) →
      (∀ i, (T.test i).geometry.epsilon = ε) →
      let X := P.reading a' T
      ∃ (E : ∀ i, PacketEvaluation C (X.test i)) (D : DifferentiatedPacketBounds (rateFamily X) E),
        WindowTrackedFamily V near growth X E ∧ (∀ i, (E i).lift = (flags i).lift) ∧
          (∀ Q, Q.Refines (P.working a') → PacketLabelGrowth (rateFamily X) E Q (growth Q)) ∧
          CommonFar X D.threshold ∧ source ≤ D.sourcePrecision ∧ join ≤ D.joinPrecision ∧
          property (RateFamily.bounds D).toUniformPacketBounds) :
    ∃ Z : SelectedHistoryFamily availability rate (P.working a'),
      Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      (UniformGoodContourPhase Z.family ∧ (UniformHorizontalPhase B → UniformHorizontalPhase Z.family)) ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family O box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧
        (Z.family.test i).geometry.sideWeight = (B.test i).geometry.sideWeight ∧
        (Z.family.test i).geometry.epsilon = (B.test i).geometry.epsilon) ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((B.test i).geometry.room sign j).domain) ∧ SelectedRateEstimates Z growth ∧
      record Z ∧ source ≤ Z.bounds.sourcePrecision ∧ join ≤ Z.bounds.joinPrecision ∧
      property Z.bounds.toUniformPacketBounds := by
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
  have earlierAngles (i : ℕ) : (earlier.test i).geometry.epsilon = ε := ((earlierCut i).2.epsilon).trans (angles i)
  obtain ⟨E, rateBounds, tracked, own, grows, far, sourceLow, joinLow, charges⟩ :=
    readSources earlier trackedEarlier angularEarlier taylorEarlier powers readingSeed marked earlierAngles
  have TA : WindowTrackedPath V near A O box :=
    trackedEarlier.of_later (fun _ => rfl) trackedEarlier.ordinary (fun i => by
      simpa only [(earlier.test i).geometry_backstep, (A.test i).geometry_backstep]
        using laterCut i)
  have horizontal (phaseB : UniformHorizontalPhase B) : UniformHorizontalPhase A :=
    uniformHorizontalPhase_of_restriction (phase phaseB)
      (fun i sign j z here => (earlier.test i).weaken_domain_subset fit here)
      (fun _ => rfl) (fun _ _ _ _ _ => rfl)
  have goodEarlier : UniformGoodContourPhase earlier := by
    apply uniformGoodContourPhase_of_restriction L.phase
    · intro i sign j z here
      rw [(earlierCut i).2.domains sign j] at here
      exact here.1
    · intro i sign j u _
      exact congrFun ((earlierCut i).2.rooms sign j).2.1 u
    · intro i
      rw [(earlierCut i).2.path]
    · intro i sign j z _
      exact logarithm_of_same_determination (earlierCut i).2.path (earlierCut i).2.determination sign j z
  have good : UniformGoodContourPhase A :=
    uniformGoodContourPhase_of_restriction goodEarlier
      (fun i sign j z here => (earlier.test i).weaken_domain_subset fit here)
      (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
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
  let Q : PreparedWindowCohort P near a' rate :=
    { family := A
      evaluation := E
      bounds := bounds
      tracked := tracked
      forward := forward
      clock_split := fun e used => by
        rcases named e used with clock | ⟨t, member, same⟩
        · exact Or.inr clock
        · rw [same]
          exact old.clock_split t member
      controls := controls
      anchors_far := (tendsto_atTop_add_const_right _ shift old.anchors_far).congr fun q => (cut q).anchor.symm
      rate_bound := fun q j u past => by
        rw [path q]
        exact old.rate q j u ((startOld q).trans_lt past) }
  obtain ⟨history, states, recorded⟩ := register Q
  let Z := Q.select history states
  have exactZ := Q.select_exact history states
  refine ⟨Z, exactZ, Eventually.of_forall fun q => ?_, fun q => ⟨?_, (cut q).anchor, ?_,
    fun sign j here => ⟨?_, fun u past _ => ?_, fun z here' _ => ?_⟩⟩, fun e used => ?_, ?_, ⟨good, horizontal⟩,
    ⟨RateFamily.losses rateBounds, rateBounds.threshold, far, fun _ _ h => h.2.2⟩, ?_, TA, tracked,
    fun i => ⟨((cut i).sidePower).trans (L.side_power i), (cut i).sideWeight, (cut i).epsilon⟩,
    (fun q sign j z here => ?_), ⟨rateBounds, rfl, grows⟩, recorded, sourceLow, joinLow, ?_⟩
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
    exact (B.test q).weaken_domain_subset fit here.1
  · exact charges

/-- At the later cut the original sources are still the literal cutoff
pieces of the selected reply. -/
theorem selected_window_successor_with_cutoffs_withRecording
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    {rate : ℝ} (a' : P.Answer)
    (record : SelectedHistoryFamily availability rate (P.working a') → Prop)
    (register : PreparedWindowRecording P near a' record)
    (old : SelectedHistoryFamily availability rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    {B : ControlledPacketTests F b (P.admission a') ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (B.test i)} {delay power : ℝ}
    (L : LaterWindowAtSelectedContours V near O box R.retainedJoins old.family (fun i => (old.evaluation i).flag) delay power B seed)
    (lower : 2 < power) (high : power ≤ V.power)
    {shift : ℝ} (delayed : delay ≤ shift) (paidBack : (P.admission a').backstep - R.backstep ≤ shift)
    {ε : Fin m → ℝ} (angles : ∀ i, (B.test i).geometry.epsilon = ε)
    {source join : ℝ} (precision : P.PreciseAtWithCutoffs a' ε source join) :
    ∃ Z : SelectedHistoryFamily availability rate (P.working a'),
      Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      (UniformGoodContourPhase Z.family ∧ (UniformHorizontalPhase B → UniformHorizontalPhase Z.family)) ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family O box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧
        (Z.family.test i).geometry.sideWeight = (B.test i).geometry.sideWeight ∧
        (Z.family.test i).geometry.epsilon = (B.test i).geometry.epsilon) ∧
      (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
        ((B.test i).geometry.room sign j).domain) ∧ SelectedRateEstimates Z growth ∧
      record Z ∧ source ≤ Z.bounds.sourcePrecision ∧ join ≤ Z.bounds.joinPrecision ∧
      (∀ q : PacketSourceIndex Z.bounds.toUniformPacketBounds, q.term.mechanism.joinIndex = none) := by
  refine selected_window_successor_with_source_property_withRecording P a' record register old held
    L lower high delayed paidBack angles (fun B => ∀ q : PacketSourceIndex B, q.term.mechanism.joinIndex = none) ?_
  intro T path room taylor power flags marks angle
  obtain ⟨E, D, tracked, lifts, grows, far, sourceLow, joinLow, cutoffs⟩ :=
    WindowTrackedPath.exists_evaluation_atAdmission_withCutoffs P a' path room taylor lower high power flags marks angle precision
  refine ⟨E, D, tracked, lifts, grows, far, sourceLow, joinLow, ?_⟩
  intro q
  exact cutoffs ⟨q.member, q.sign, q.band, q.atom, q.requested, q.word, q.word_requested, q.direction, q.index⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
