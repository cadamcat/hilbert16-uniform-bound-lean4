import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Negative-prefix values at selected marked members -/

set_option autoImplicit false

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

/-- A common lower bound for cutoff source precision, both at the recorded
cost and after comparison with its baseline.
Source: `03-separation.tex:174–204`; `04-calculus.tex:46–77,407–432`. -/
def ResponseCutoffPrecisionAtLeast
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (floor : ℝ) : Prop :=
  ∀ i sign j a ha word hw direction q,
    let source := (O.bounds.sources i sign j a ha word hw direction).source q
    match source.mechanism with
    | .cutoff .. => floor ≤ source.precision ∧ floor ≤ source.precision * source.costLower
    | .join .. => True

/-- The cleanup rate on a marked response with source-loss bounds. The rate
and angle use the finite request and its given cutoff precision floor.
Source: `04-calculus.tex:407–432,505–537,540–558`. -/
def NegativeRateBelowLastAfterWithSourceLosses
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  C.tree.array.IsPositive → ZeroPrefixPruned C → ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ), IsOpen room ∧ Hilbert16.Blueprint.complexify b ∈ room ∧ 0 ≤ lead ∧
      ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
        J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∀ floor : ℝ, 0 < floor →
        ∃ c₀ θ₀ sideFloor : ℝ, 0 < c₀ ∧ 0 < θ₀ ∧
          ∀ c : CoreConfiguration D continuation room words, c.AnglesBelow θ₀ →
            sideFloor ≤ (D.plan c.Q).working.minimumSideWeight → c.Demands E → c.Asked →
            c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
            ResponseSourceLosses c.O → ResponseCutoffPrecisionAtLeast c.O floor →
            c.ChildDecayAtOn c₀ (fun p => lead ≤ familyLead c.A p.i p.z)

/-- The negative-prefix estimates of a selected marked member are read on its
bounded responses with source-loss bounds.
Source: `04-calculus.tex:407–432,505–537,540–558`. -/
def PreparedNegativePrefixValues : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C K : PacketCore Tag F n b} (V : ServedChart K)
    (D : PacketData C) (continuation : RoomComplexPathSupply C D) (_hm : 0 < m),
    PreparedMarkedRead V D continuation → NegativeRateBelowLastAfterWithSourceLosses D continuation V.mark

end Hilbert16.CleanRoom.Route
