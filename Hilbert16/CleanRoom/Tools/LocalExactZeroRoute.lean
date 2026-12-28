import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MoveRecords
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedOrderOneChart
import Hilbert16.CleanRoom.Tools.ClosedPromotedChart
import Hilbert16.CleanRoom.Tools.ExactZeroClosedMembers
import Hilbert16.CleanRoom.Tools.FamilyChartCases
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.CleanRoom.Tools.ListedJointRecords
import Hilbert16.CleanRoom.Tools.OrphanMoves
import Hilbert16.CleanRoom.Tools.OrphanServedLists
import Hilbert16.CleanRoom.Tools.RawAngular
import Hilbert16.CleanRoom.Tools.RecordedRouteClosure
import Hilbert16.CleanRoom.Tools.RelativeLeafCompletion
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StackGraphCases
import Hilbert16.CleanRoom.Tools.UnboundedVisibleClosed
/-! # The route to the exact zero chart, with its open leaves as named premises

The exact zero chart of the initial positive scalar (the statement of `local_exact_zero_chart`) from the leaves on which
the work is open, each a named premise of the route theorem:

* the record of the calculation at the root: the one-member list of the scalar is recorded, and every eligible
  saturation of its flag has a tested packet whose one-member list is recorded (`RecordedRetests`);
* the formula calculus of the prepared origin, from the inputs of `formulaClosure_of_records`. The law of a list gives
  its joint law and every solved list is recorded (`JointGrowth.listedJoint`, `solvedListsRecorded`), and the ordinary
  moves keep the record (`StackCases.affineListedLaw`, `StackCases.passiveListedLaw`, `StackCases.sectionListedLaw`).
  The open ones are the served lists of the histories and of the raw stacks which index no positive history, the solver
  of served lists of every regular square, the angular datum laws of the positive slots of the raw stacks, and the local
  formation of the nonpolynomial operations.

The selected graph arrays and the room of solved charts are proved: the selected solution of a regular square keeps the
calculated arrays of its graph and its room is cofinal (`Stage.selected_calculated`, `Stage.selected_cofinal`). From
these the order one visible chart, the promoted lift near the solved room and the fixed closed residuals are proved, and
the immediate exit of the coarse family is proved. The far center case is proved from the selected graph arrays, the
relative primitive library, the finite retests along the selected graph arrays and the solved rooms. The guarded
recursion assembles the coarse families on the original free slice with room and inverse record bounds across the added
free inputs.
Source: `04-calculus.tex:141–241,494–605,825–1105`; `05-elimination.tex:618–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.InductionCases
  Hilbert16.CleanRoom.StackCases

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The selected graph outputs carry the arrays of the finite substitution: the selected solution keeps the calculated
arrays of its graph. -/
theorem pureSelectedGraphArrays_of_selected (source : RootCertificate P A) : PureSelectedGraphArrays source :=
  fun H idx reg ok => Stage.selected_calculated _ _ idx H.ready reg ok

/-- The regimes of a chart before a solve enter the room of the solved chart: the room of the selected solution is
cofinal. -/
theorem solvedRoomCofinal_of_selected (source : RootCertificate P A) : SolvedRoomCofinal source :=
  fun H idx reg ok W => Stage.selected_cofinal _ _ idx H.ready reg ok W

/-- The exact zero chart of the initial positive scalar along the route, from its open leaves.
Premises: `record` (the one-member list of the scalar is recorded), `retests` (every eligible saturation of the flag of
the prepared certificate has a tested packet whose one-member list is recorded), and the open inputs of
`formulaClosure_of_records` (the joint law of a listed law, the record of every solved list and the records of the ordinary
moves are proved): `formation` (local formation of the nonpolynomial
operations), `servedLists` (served lists of every history), `solves` (the solver of served lists of every regular
square), `rawServed` (served lists of the raw stacks which index no positive history) and `raw` (angular datum laws of
the positive slots of the raw stacks).
Source: `04-calculus.tex:141–241,494–605,825–1133`; `05-elimination.tex:618–626,687–705,1098–1125`. -/
theorem local_exact_zero_chart_of_route {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (positive : P.Positive)
    (A : PacketRegimeWitness P.core) (source : RootCertificate P A)
    (hzero : ∀ q, P.value (A.point q) = 0)
    -- The record of the calculation at the root
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (retests : RecordedRetests source.prepared)
    -- Section 4: the open inputs of `formulaClosure_of_records`
    (formation : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack source.prepared.prepared Y B → PacketFormula.OtherFormation Y B)
    (servedLists : ∀ {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)} {B : PacketRegimeWitness (Y 0).core}
      (H : StageHistory source.prepared.prepared Y B), H.ServedLists)
    (solves : SolvesEverySquare) (rawServed : RawServedLists source.prepared.prepared)
    (raw : RawAngular source.prepared.prepared) :
    Nonempty (ExactZeroChart P A) := by
  have calculus : Packages.FormulaPacketClosure source.prepared :=
    formulaClosure_of_records source JointGrowth.listedJoint solvedListsRecorded formation
      StackCases.affineListedLaw StackCases.passiveListedLaw StackCases.sectionListedLaw servedLists solves rawServed raw
  have arrays : PureSelectedGraphArrays source.prepared := pureSelectedGraphArrays_of_selected source.prepared
  have solved : SolvedRoomCofinal source.prepared := solvedRoomCofinal_of_selected source.prepared
  have far : UnboundedVisible source := unboundedVisible_of_retests arrays (relativePrimitiveNearLibrary record retests)
    (fun I J g => retestAlong_of_pureSelectedGraphArrays calculus arrays I J g) solved
  exact exact_zero_of_closed_leaves positive record retests hzero calculus arrays solved far
    (simpleVisibleChart_closed record retests arrays)

#print axioms pureSelectedGraphArrays_of_selected
#print axioms solvedRoomCofinal_of_selected
#print axioms local_exact_zero_chart_of_route

end Hilbert16.CleanRoom.Route
