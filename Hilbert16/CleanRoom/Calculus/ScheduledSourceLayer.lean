import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Separation.SuccessorFamilies
/-! # The common strip of a member and its earlier chart

Read the earlier chart on the same reference family, with its own
finite demand, at the same actual angles. Its working cut starts no
later than that of the member. A certified recording at this cut
then gives the native histories for the member's selected reply.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledWindowCohort

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart Out} {U : ServedChart C}
  {growth source : PacketRequest m n k b → ℝ} {near area : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData V.carrier Out growth} {a : P.Answer}
  {B : ScheduledScalarData U.carrier C source} {x : B.Answer}

/-- The earlier chart pays its own controls within the total reserved
distance. Its working orders need only fit the admitted family. -/
structure FitsSource (P : ScheduledScalarData V.carrier Out growth) (a : P.Answer)
    (B : ScheduledScalarData U.carrier C source) (x : B.Answer) : Prop where
  fit : ControlFit (B.admission x) (P.admission a)
  box : (P.admission a).ordinary.larger ⊆ (B.admission x).ordinary.larger
  earlier : (P.working a).backstep ≤ (B.working x).backstep
  held : HeldAngleFit (P.working a) (B.working x)
  joins : (B.working x).retainedJoins = (P.working a).retainedJoins

set_option maxHeartbeats 4200000 in
theorem hasSource_of_flags {K : PacketCore Tag F n b} {base : PacketData K}
    (Q : ScheduledWindowCohort P near a base.uniform_forward_anchors.rateConstant)
    (flag : ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R},
      PacketFlagEvaluation Out T → PacketFlagEvaluation C T)
    (lift : ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R} (e : PacketFlagEvaluation Out T),
      (flag e).lift = e.lift)
    (chart : U.chart = V.chart) (marks : U.mark = V.mark)
    (power : V.power ≤ U.power) (subset : near ⊆ area)
    (paid : FitsSource P a B x)
    (sourceAt : ∀ T : ScheduledWindowCohort B area x base.uniform_forward_anchors.rateConstant, T.HasSource base) :
    Q.HasSource base := by
  let W := B.admission x
  let R := P.admission a
  let A := Q.reference
  have within : PacketFamilyOrdinaryRange A W.ordinary := PacketFamilyOrdinaryRange.of_box_subset _ _ paid.box
  let Y := testsAtControls W A within
  let h := paid.fit.refines
  let Z := fullRoomWeakenFamily Y h Y.commonBound le_rfl
  obtain ⟨O, box, tracked⟩ := Q.strips
  have strip : WindowTrackedPath V near Z O box := by
    refine tracked.of_later (fun _ => rfl) ?_ (fun _ => sub_le_sub_left paid.fit.backstep _)
    intro i
    change (A.test i).ordinary.weaken paid.fit.jet = O.test W.jetOrder i
    rw [show (A.test i).ordinary = O.test R.jetOrder i from tracked.ordinary i]
    exact O.test_weaken _ i
  have refs : FrameReferences U.chart Z := by rw [chart]; exact strip.references
  have old : WindowTrackedPath U area Z O box :=
    ⟨⟨strip.whole, refs, strip.compact, strip.inside.trans subset, strip.range,
      strip.slow, strip.ordinary, strip.started⟩, strip.explicit⟩
  have angular : Z.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines h (fun _ => rfl) (testsAtControls_angular within Q.angular)
  have earlierTaylor : Nonempty (OrdinaryTaylorControl Y (requestAtControls W R).taylorOrder) :=
    Q.carried.taylor
  have jets : Nonempty (OrdinaryTaylorControl Z W.taylorOrder) :=
    ordinaryTaylorControl_of_weaken h (fun _ => rfl) earlierTaylor
  obtain ⟨p, low, high, powers⟩ := Q.tracked.power
  have powerZ (i : ℕ) : (Z.test i).geometry.sidePower = p := powers i
  let flags (i : ℕ) := flag (weakenFlag (flagAtControls W (within i) (Q.flags i)) h)
  have marked (i : ℕ) : (flags i).lift = U.mark (Z.test i).path.freeLog := by
    unfold flags
    rw [lift, marks]
    exact Q.marks i
  let fit := refines_replyReference (B.working x) (B.reserve_nonnegative x)
  let seeds (i : ℕ) := weakenFlag (flags i) fit
  obtain ⟨E, bounds, reading, lifts, _⟩ := B.trackedReply x old angular jets low (high.trans power) powerZ seeds marked
  obtain ⟨controls⟩ := familyControls_of_angular reading.angular
  let native : ScheduledWindowCohort B area x base.uniform_forward_anchors.rateConstant := {
    reference := Z
    strips := ⟨O, box, old⟩
    angular := angular
    carried := U.carrier_carries.mpr ⟨old.rulesTo, fun i => (powerZ i).trans_le (high.trans power), old.references, jets⟩
    flags := flags
    marks := marked
    evaluation := E
    bounds := bounds
    tracked := reading
    forward := fun H free names extra bound => Q.forward H free names extra
      (bound.trans (add_le_add_left paid.fit.backstep _))
    clock_split := Q.clock_split
    controls := controls
    anchors_far := Q.anchors_far
    rate_bound := fun i j u past => Q.rate_bound i j u ((A.test i |>.geometry_backstep.trans_le
      ((sub_le_sub_left paid.fit.backstep _).trans_eq (Z.test i).geometry_backstep.symm)).trans_lt past) }
  obtain ⟨demand, T, index, cofinal, certified, held, joins, names, back, onSource⟩ := sourceAt native
  have before (i : ℕ) : (native.family.test i).geometry.commonStart ≤ (Q.family.test i).geometry.commonStart := by
    rw [(native.family.test i).geometry_backstep, (Q.family.test i).geometry_backstep]
    exact sub_le_sub_left paid.earlier _
  refine ⟨demand, T, index, cofinal, certified, fun j hj => ?_, joins.trans paid.joins, names, back, ?_⟩
  · exact (held j (paid.joins.symm ▸ hj)).trans (paid.held j hj)
  · intro i
    obtain ⟨path, anchor, start, lift, side, angles, good⟩ := onSource i
    rw [marks] at lift
    exact ⟨path, anchor, start.trans (before i), lift, side, angles,
      fun sign j u past => good sign j u ((before i).trans_lt past)⟩

theorem hasSource_of_earlier {K : PacketCore Tag F n b} {base : PacketData K}
    (Q : ScheduledWindowCohort P near a base.uniform_forward_anchors.rateConstant)
    (same : SameFrame Out C) (chart : U.chart = V.chart) (marks : U.mark = V.mark)
    (power : V.power ≤ U.power) (subset : near ⊆ area)
    (paid : FitsSource P a B x)
    (sourceAt : ∀ T : ScheduledWindowCohort B area x base.uniform_forward_anchors.rateConstant, T.HasSource base) :
    Q.HasSource base :=
  Q.hasSource_of_flags (fun e => same.flag e) (fun _ => rfl) chart marks power subset paid sourceAt

set_option maxHeartbeats 4200000 in
theorem hasSource_of_recording (Q : ScheduledWindowCohort P near a ctx.uniform_forward_anchors.rateConstant)
    (same : SameFrame Out C) (chart : U.chart = V.chart) (marks : U.mark = V.mark)
    (power : V.power ≤ U.power) (subset : near ⊆ area)
    (paid : FitsSource P a B x)
    (record : ScheduledWindowRecording B area x (ctx.uniform_forward_anchors.certified (B.working x))) :
    Q.HasSource ctx := by
  refine Q.hasSource_of_earlier same chart marks power subset paid ?_
  intro native
  obtain ⟨history, states, certified⟩ := record native
  let T := native.select history states
  exact ⟨B.working x, T, id, tendsto_id, certified, fun _ _ => le_rfl, rfl, fun e he => ⟨e, he, rfl⟩,
    fun e he => ⟨e, he, rfl⟩, fun i => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl,
      (native.tracked.lifts i).symm, le_rfl, rfl, fun _ _ _ _ => rfl⟩⟩

#print axioms hasSource_of_flags
#print axioms hasSource_of_earlier
#print axioms hasSource_of_recording

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledWindowCohort
