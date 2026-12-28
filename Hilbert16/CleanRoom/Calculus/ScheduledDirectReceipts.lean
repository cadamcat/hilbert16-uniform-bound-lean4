import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ReservedWindowStartTransport
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorReceipts
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectState
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledHeadSource
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded families of the native scalar on a common frame

The same answer is certified after a later choice of the ordinary
start. The earlier reference and the selected cuts thus give both
the native histories and their source on every smaller ordinary room.
Source: `03-separation.tex:91–147,191–205,1131–1166,1211–1299,1335–1392`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan

open Set Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}
  (B : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)
  (move : B.Rebases advance) (order : ℕ) (coherence : PacketCoherence C order B.firstPlan)

local notation "D" => B.datum advance move order coherence

theorem starts : CertifiedFamilyStartRestrictions (B.production advance move) := by
  rintro _ old s anchor ⟨a, rfl, held⟩ hs moved starts
  obtain ⟨Q⟩ := packet_start_restriction_proof C (P.working a) ℕ old.family old.evaluation old.bounds s anchor hs moved starts
  let cut := Q.controlled
  let bounds := Q.differentiated.bounds
  have tracked := held.of_startRestriction Q hs moved
  have cuts (i : ℕ) := cut.tests i
  have after (i : ℕ) : (old.family.test i).geometry.commonStart ≤ (cut.family.test i).geometry.commonStart :=
    (hs i).trans (cuts i).start.symm.le
  have forward : cut.family.UniformClockFreeThresholds := by
    intro H free comparisons backstep paidBackstep
    obtain ⟨N, ready⟩ := old.forward H free (cut.threshold ▸ comparisons) backstep paidBackstep
    refine ⟨N, fun i late u past => ?_⟩
    rw [(cuts i).path]
    apply ready i late u
    rw [(cuts i).anchor] at past
    exact (sub_le_sub_right (moved i) backstep).trans past
  obtain ⟨controls⟩ := familyControls_of_angular tracked.angular
  let next : SelectedHistoryFamily (B.supply advance) 2 (P.working a) :=
    { family := cut.family
      evaluation := Q.evaluation
      bounds := bounds
      history := fun i =>
        (⟨a, cut.family.reindex (fun _ : Unit => i), fun _ => Q.evaluation i,
          bounds.reindex (fun _ : Unit => i), (tracked.member i).members⟩ :
          DirectWindowState near P)
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := forward
      clock_split := fun e he => old.clock_split e (cut.threshold ▸ he)
      controls := controls
      anchors_far := tendsto_atTop_mono (fun i => (moved i).trans (cuts i).anchor.ge) old.anchors_far
      rate := fun i j u past => by
        rw [(cuts i).path]
        exact old.rate i j u ((after i).trans_lt past) }
  exact ⟨next, ⟨a, rfl, tracked⟩, cuts, fun i => (Q.agreement i).lifts, cut.threshold⟩

theorem carried : CarriedHistories D (D).availability := by
  intro h
  change DirectWindowState near P at h
  obtain ⟨O, box, tracked⟩ := h.held.strips
  obtain ⟨p, _, high, power⟩ := h.held.power
  exact ⟨h.held.rules (), (power ()).trans_le high, tracked.references ()⟩

theorem receipts (lifts : Nonempty (RoomComplexPathSupply C D)) : DatumReceipts D := by
  refine ⟨lifts, B.starts advance move, CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions move, ?_⟩
  exact packetDatumOnReservedCarriedHistories_forward V.carrier B.regime B.firstPlan
    (fun R => P.ordinary (B.first R)) order coherence (B.supply advance) (B.production advance move)
    growth rfl B.reserve B.reserve_nonnegative B.firstReplies (B.states advance).availability_growth
    (fun _ _ here => (List.not_mem_nil here).elim)

theorem retained {s : RoomComplexPathSupply C D} (marked : MarkedSamples V.mark s.rooms s.evaluations s.ready) :
    RetainedContinuation D V.mark :=
  ⟨fun _ _ _ rooms => ⟨rooms.1, rooms.2.1⟩, B.carried advance move order coherence, s, marked⟩

theorem sources {area : Set (ComplexSpace n)} (sub : area ⊆ near) (a : P.Answer)
    (Q : ScheduledWindowCohort P area a (D).uniform_forward_anchors.rateConstant) : Q.HasSource D :=
  Q.hasSource_of_recording (show SameFrame C C from ⟨rfl, rfl, rfl, rfl⟩) rfl rfl le_rfl subset_rfl
    (B := P) (x := a) ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl,
      fun _ _ => le_rfl, rfl⟩ (B.records advance sub a)

#print axioms starts
#print axioms carried
#print axioms receipts
#print axioms retained
#print axioms sources

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan
