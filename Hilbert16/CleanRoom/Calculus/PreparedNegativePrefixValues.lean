import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
/-! # Negative-prefix values at selected marked members -/

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

private abbrev ledgerWords : LaterWordsFamily := fun _ _ => True

/-- The selected datum belongs to one occurrence of the actual list, with
its core identified before reading the dependent datum. Its working plans
use the selected list answers in their own ordinary rooms.
Source: `04-calculus.tex:42–77,223–241,663–713,751–817`. -/
def PreparedListedDatumOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C K : PacketCore Tag F n b} (V : ServedChart K) (D : PacketData C) : Prop :=
  ∃ (count : ℕ) (members : Fin count → FrameAtom K) (index : Fin count)
    (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    PreparedFiniteListLaw (ledgerWords (m := m) (n := n) (k := k) (b := b)) V near order members ∧
    (members index).core = C ∧ D.coherenceOrder = order ∧
    ∃ (growth : Fin count → PacketRequest m n k b → ℝ)
      (answers : PreparedListAnswers V members growth (ledgerWords (m := m) (n := n) (k := k) (b := b)))
      (datums : ∀ i, PacketData (members i).core),
      answers.ShortWindows ∧ HEq (datums index) D ∧
      (∀ i Q R, Q.SameGrowthShape R → growth i Q = growth i R) ∧
      (∀ i, (datums i).uniform_forward_anchors.growthBound = growth i) ∧
      ∀ request, Nonempty (PreparedListJointPlan answers datums request)

/-- A ready marked input carries the actual working and reserved replies
at the marks of its selected chart.
Source: `04-calculus.tex:42–77,223–241,663–713,751–817`. -/
def PreparedMarkedRead {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C K : PacketCore Tag F n b} (V : ServedChart K)
    (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  PreparedListedDatumOn V D ∧
  CarriedOnPlans D V.chart V.power ∧
  (∀ (Q : PacketRequest m n k b) {ι : Type}
    (B : ControlledPacketTests F b
      ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι),
    ChartCarries V.chart V.power B → D.carrier.Carries B) ∧
  DatumReceipts D ∧ ForwardContinuation D continuation ∧
  PreparedRetainedReplyInputsInReservedClasses D continuation ∧
    MarkedSamples V.mark continuation.rooms continuation.evaluations continuation.ready ∧
    (∀ hm : 0 < m, PreparedMarkedNativeSchedules V D hm)

end Hilbert16.CleanRoom.Route
