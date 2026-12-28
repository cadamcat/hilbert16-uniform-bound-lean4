import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.SelectedBoundedReplyRead
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The marked response for the fixed set of deleted children

The common negative rate is used directly on the native response.
Only the gap transitions are needed to supply the raw domains of
the negative children of each zero prefix.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {Q R : PacketRequest m n k b}

def ChildJetReply (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (Q : ChildCut m k b) (R : PacketRequest m n k b) (rate lead : ℝ) : Prop :=
  ∀ {ι : Type} (A : ControlledPacketTests F b Q.working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) {controls : FamilyControls m},
    A.WithinWindowControls controls → Q.Admits D A →
    (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
    (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧ TargetChildJets O R rate lead

set_option maxHeartbeats 2600000 in
theorem childJetReply_of_inputs (forward : ForwardContinuation D S) (full : FullForwardData D)
    {words demand : PacketRequest m n k b} {room : Set (ComplexSpace n)}
    {E : List (PacketRequest m n k b)} {rate lead lower angle budget η : ℝ}
    {cut : CleanupTruncations C R} {bound : ℕ}
    (decay : ∀ c : CoreConfiguration D S room words, c.AnglesBelow angle →
      lower ≤ (D.plan c.Q).working.minimumSideWeight → c.Demands E → c.Asked →
      c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
      c.ChildDecayAtOn rate (fun p => lead ≤ familyLead c.A p.i p.z))
    (before : words.SameBeforeCeiling R) (retained : ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ angle)
    (gaps : GapTransitionsAtBands R)
    (paid : ReplyInputsAt D S R cut E room bound lower angle budget η demand Q) :
    ChildJetReply D mark (ChildCut.ofDatum D Q) R rate lead := by
  obtain ⟨refines, ready, working, jetBound, taylorBound, _, closed, side, angles, _, demands,
    _, _, coefficients, agree, labels, _⟩ := paid
  intro ι A seed controls within admitted marks rates
  have rooms := S.rooms.selected_angular Q ι A admitted seed
  obtain ⟨taylor, _, _⟩ := within.jets
  obtain ⟨O, keeps, accepts, roomsO, _, taylorO, _, _, cuts, _, growth, targets, _⟩ :=
    forward demand Q ready ι A seed (full.covers Q A) rooms taylor rates
  let c : CoreConfiguration D S room words :=
    { request' := R, before := before, joinGaps := gaps.joins, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed, backstep := working.2.2.2.2.2.2.2.2.2.2.1, coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := full.covers Q A,
      angular := admitted.1, carried := admitted.2.1, cap := A.cap_control, rooms := rooms, taylor := taylor,
      rateGap := rates, O := O, keeps := keeps, accepts := accepts, roomsO := roomsO, taylorO := taylorO,
      cuts := cuts, atTargets := targets }
  exact ⟨O, keeps, c.targetChildJets gaps
    (decay c ⟨retained, angles⟩ side demands growth marks ⟨controls, within⟩)⟩

#print axioms childJetReply_of_inputs

end Hilbert16.CleanRoom
