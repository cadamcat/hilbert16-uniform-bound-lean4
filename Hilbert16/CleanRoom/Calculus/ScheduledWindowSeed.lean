import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedControls
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowRecut
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowCertifiedReading
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowReadingRecut
import Hilbert16.CleanRoom.Calculus.ScheduledCalibratedSeeds
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded seed on a fitted strip

A fixed advance of two puts the selected columns beyond the
comparison thresholds. The admitted and working tests have the same
free path, ordinary input, contours and marks at these columns.
Source: `03-separation.tex:91–112,142–172,1335–1354`;
`04-calculus.tex:42–77,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {W : PacketRequest m n k b}

set_option maxHeartbeats 4500000 in
theorem ScheduledWindowRecording.seed
    (P : ScheduledScalarData V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {supply : PacketAvailability C plan}
    (a : P.Answer) (record : SelectedHistoryFamily supply 2 (P.working a) → Prop)
    (register : ScheduledWindowRecording P near a record)
    {B : ControlledPacketTests F b (P.admission a) ℕ} {O : StripTests n b ℕ}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    (power : ∀ i, (B.test i).geometry.sidePower = V.power)
    (seed : ∀ q, PacketFlagEvaluation C (B.test q))
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (same : ∀ q, (seed q).lift = (E q).lift) (lifts : ∀ q, (E q).lift = V.mark (B.test q).path.freeLog)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q))
    (past : ∀ q, ((P.reading a B).test q).geometry.commonStart + 2 < (z q).re)
    (within : box ⊆ (P.working a).ordinary.larger)
    {side : ℝ} (angles : ∀ i, (B.test i).geometry.epsilon = (P.working a).maximumJoinEpsilon)
    (weight : ∀ i, (B.test i).geometry.sideWeight ≤ side)
    {K : ComplexPathLiftControl} {H : RateThreshold m}
    (withinK : WithinControls B K H side)
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q)) :
    ∃ S : SelectedHistoryFamily supply 2 (P.working a),
      S.Exact ∧ S.family.threshold.ClockFree ∧ WindowTrackedFamily V near growth S.family S.evaluation ∧
      PreparedWindowSeedControls V near S.family side ∧
      WithinControls S.family K H side ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      (∀ q, (S.family.test q).geometry.commonStart = ((P.reading a B).test q).geometry.commonStart + 2) ∧
      (∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q)) ∧
      record S := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let anchor (i : ℕ) := (B.test i).workingAnchor + 2
  have later (i : ℕ) : (B.test i).workingAnchor ≤ anchor i := le_add_of_nonneg_right (by norm_num)
  obtain ⟨cut, flags, rooms, jets, _, kept⟩ :=
    contextTests_reanchor_at_order B angular seed taylor anchor later
  let X := rateFamily cut.family
  let A := P.reading a X
  have moved : WindowTrackedPath V near X O box :=
    T.of_later (fun i => (cut.tests i).path) (fun i => (cut.tests i).ordinary.trans (T.ordinary i))
      (fun i => by change _ ≤ (cut.family.test i).workingAnchor - _; rw [(cut.tests i).anchor]; exact sub_le_sub_right (later i) _)
  have cutPower (i : ℕ) : (X.test i).geometry.sidePower = V.power := (cut.tests i).sidePower.trans (power i)
  let literal (i : ℕ) := weakenFlag (flags i) fit
  have marked (i : ℕ) : (literal i).lift = V.mark (X.test i).path.freeLog :=
    ((kept i).1.trans ((same i).trans (lifts i))).trans
      (congrArg (fun path => V.mark path.freeLog) (cut.tests i).path.symm)
  obtain ⟨out, bounds, tracked, hasLift, _⟩ :=
    P.trackedReply a moved rooms jets V.room le_rfl cutPower literal marked
  have restriction (i : ℕ) : PacketTestStartRestriction ((P.reading a B).test i) (A.test i)
      (((P.reading a B).test i).geometry.commonStart + 2) (anchor i) := by
    have eq : ((P.reading a B).test i).geometry.commonStart + 2 = anchor i - (P.working a).backstep := by
      rw [((P.reading a B).test i).geometry_backstep]
      change (B.test i).workingAnchor - _ + 2 = (B.test i).workingAnchor + 2 - _
      ring
    rw [eq]
    exact (cut.tests i).on_weaker_request fit (later i)
  have free : A.threshold.ClockFree :=
    fun e he => (rateGapThreshold_shape cut.family he).1.clockFree
  have next : X.UniformClockFreeThresholds := by
    intro H _ names extra nonneg
    obtain ⟨N, ready⟩ := eventually_atTop.mp (forward H (RateFamily.rates (A := cut.family) names))
    refine ⟨N, fun i late u after => ?_⟩
    change H.Ready (cut.family.test i).path u
    rw [(cut.tests i).path]
    refine ready i late u ?_
    change (cut.family.test i).workingAnchor - extra ≤ u at after
    rw [(cut.tests i).anchor] at after
    rw [(B.test i).geometry_backstep]
    dsimp only [anchor] at after
    linarith
  obtain ⟨controls⟩ := familyControls_of_angular tracked.angular
  let Q : ScheduledWindowCohort P near a 2 :=
    { reference := X
      strips := ⟨O, box, moved⟩
      angular := rooms
      carried := V.carrier_carries.mpr ⟨moved.rulesTo, fun i => (cutPower i).le, moved.references, jets⟩
      flags := flags
      marks := marked
      evaluation := out
      bounds := bounds
      tracked := tracked
      forward := next
      clock_split := fun e he => Or.inl (free e he)
      controls := controls
      anchors_far := (tendsto_atTop_add_const_right _ 2 far).congr fun i => (cut.tests i).anchor.symm
      rate_bound := fun i l u after => by
        change (cut.family.test i).geometry.commonStart < u at after
        rw [(cut.family.test i).geometry_backstep, (cut.tests i).anchor] at after
        change (cut.family.test i).path.referenceLog l u ≤ 2 * (cut.family.test i).path.rate l u
        rw [(cut.tests i).path]
        apply rate i l u
        rw [(B.test i).geometry_backstep]
        dsimp only [anchor] at after
        linarith }
  obtain ⟨history, states, stored⟩ := register Q
  have strip : WindowTrackedPath V near A O box :=
    moved.of_later (fun _ => rfl) moved.ordinary
      (fun i => sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) (X.test i).workingAnchor)
  exact ⟨Q.select history states, Q.exact_select history states, free, tracked,
    ⟨fun i => (cut.tests i).epsilon.trans (angles i), cutPower, fun i => (cut.tests i).sideWeight.trans_le (weight i),
      O, box, strip, within⟩, (withinK.on_start_restriction cut).rateFamily.weaken fit rfl,
    fun i => ((calibrated i).on_restriction (cut.tests i)
      (by rw [(cut.tests i).anchor]; exact sub_le_sub_right (later i) _)).on_weaker_request fit,
    fun i => (restriction i).start,
    fun i => (points i).on_restriction (restriction i)
      ((hasLift i).trans ((kept i).1.trans (same i))) (past i), stored⟩

#print axioms ScheduledWindowRecording.seed

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
