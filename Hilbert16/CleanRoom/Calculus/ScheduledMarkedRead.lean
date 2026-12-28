import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlans
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Negative-prefix estimates at marked scheduled members

All eight conditions refer to the selected datum and continuation.
The common plan reads the actual answer of the scheduled list and
the negative-label calculation follows its recorded word occurrences.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,407–432,494–537`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

/-- The selected datum belongs to one occurrence of the actual list, with
its core identified before reading the dependent datum. Its working plans
use the selected list answers in their own ordinary rooms.
Source: `04-calculus.tex:42–77,223–241,663–713,751–817`. -/
def ScheduledListedDatumOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C K : PacketCore Tag F n b} (V : ServedChart K) (D : PacketData C) : Prop :=
  ∃ (count : ℕ) (members : Fin count → FrameAtom K) (index : Fin count)
    (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    ScheduledPreparedFiniteListLaw V near order members ∧
    (members index).core = C ∧ D.coherenceOrder = order ∧
    ∃ (growth : Fin count → PacketRequest m n k b → ℝ)
      (answers : ReserveDraft.ScheduledPreparedListAnswers V members growth)
      (datums : ∀ i, PacketData (members i).core),
      answers.toPreparedListAnswerData.ShortWindows ∧ answers.AnnouncesControls ∧ HEq (datums index) D ∧
      (∀ i Q R, Q.SameGrowthShape R → growth i Q = growth i R) ∧
      (∀ i, (datums i).uniform_forward_anchors.growthBound = growth i) ∧
      ∀ request, Nonempty (ReserveDraft.ScheduledJointPlan answers.toPreparedListAnswerData datums request)

/-- A ready marked input carries the actual working and reserved replies
at the marks of its selected chart.
Source: `04-calculus.tex:42–77,223–241,663–713,751–817`. -/
def ScheduledMarkedRead {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C K : PacketCore Tag F n b} (V : ServedChart K)
    (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  ScheduledListedDatumOn V D ∧
  CarriedOnPlans D V.chart V.power ∧
  (∀ (Q : PacketRequest m n k b) {ι : Type}
    (B : ControlledPacketTests F b
      ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι),
    ChartCarries V.chart V.power B → D.carrier.Carries B) ∧
  DatumReceipts D ∧ ForwardContinuation D continuation ∧
  PreparedRetainedReplyInputsInReservedClasses D continuation ∧
    MarkedSamples V.mark continuation.rooms continuation.evaluations continuation.ready ∧
    (∀ hm : 0 < m, ScheduledMarkedNativeHistories V D hm)

/-- The selected marked replies give the finite negative-prefix rate,
with the cutoff floor read on the actual response. -/
theorem ScheduledMarkedRead.negativeRate {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C K : PacketCore Tag F n b} {V : ServedChart K}
    {D : PacketData C} {S : RoomComplexPathSupply C D}
    (marked : ScheduledMarkedRead V D S) (hm : 0 < m) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  obtain ⟨_, _, _, _, _, _, _, native⟩ := marked
  exact negativeRateBelowLastAfter_of_scheduledNativeHistories hm (native hm)

#print axioms ScheduledMarkedRead.negativeRate

end Hilbert16.CleanRoom.Route
