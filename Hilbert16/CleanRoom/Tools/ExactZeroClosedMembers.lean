import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.BoundedVisibleMode
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ChartRecursionSlices
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedPromotedChart
import Hilbert16.CleanRoom.Tools.ClosedVisibleMembersAssembly
import Hilbert16.CleanRoom.Tools.ExactZeroClosedCharts
import Hilbert16.CleanRoom.Tools.FamilyChartCases
import Hilbert16.CleanRoom.Tools.PromotionClosedMember
import Hilbert16.CleanRoom.Tools.RelativeLeafCompletion
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestAlongStages
import Hilbert16.CleanRoom.Tools.StoredCenterSectionHolds
import Hilbert16.CleanRoom.Tools.StoredThicknessFamilySlices
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The exact zero chart from the closed center cases

The promoted lift uses the selected graph arrays and solved chart rooms.
The guarded recursion combines the bounded placement and the coarse families
on the original free slice, including their inverse record bounds across
added free inputs. The far center and order one visible cases finish the
exact zero chart.
Source: `05-elimination.tex:618–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The visible mode of the promotion from the formula calculus, the selected
graph arrays and the room of solved charts. -/
theorem promoteVisibleChart_closed {origin : RootCertificate P A} (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared) : PromoteVisibleChart origin :=
  promote_visible_chart_of_members (closedPromotedLiftNear solved)
    (closed_visible_members arrays (relativePrimitiveNearLibrary record recorded)
      (fun I J g => (retestAlongStages_of_pureSelectedGraphArrays calculus arrays I J g).toRetestAlong) solved)

/-- The exact zero chart from the leaves of the far and the bounded center
cases, the coarse mode of the bounded case and the order one visible chart,
given the room of solved charts. -/
theorem exact_zero_of_closed_members {origin : RootCertificate P A}
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (far : UnboundedVisible origin) (placement : BoundedChartPlacement origin)
    (single : SimpleVisibleChart origin)
    (coarse : BoundedCoarse origin (fun Y j θ => CoarseFamily Y j θ)) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_closed_charts positive record zero calculus arrays solved far placement single coarse
    (promoteVisibleChart_closed record recorded calculus arrays solved)

/-- The guarded three-mode recursion yields an exact zero chart. Its coarse
families are assembled on the original free slice, with the added free
inputs varying in the controlled rooms of the selected members.
Source: `05-elimination.tex:618–685,710–834,870–1036`. -/
theorem exact_zero_of_closed_leaves {origin : RootCertificate P A}
    (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (far : UnboundedVisible origin) (single : SimpleVisibleChart origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_slice_cases positive record recorded zero calculus arrays solved far single
    (thickness_family_of_stored_onSlices origin arrays (storedCenterSection calculus arrays) solved)

#print axioms promoteVisibleChart_closed
#print axioms exact_zero_of_closed_members
#print axioms exact_zero_of_closed_leaves

end Hilbert16.CleanRoom.InductionCases
