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
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedCharges
import Hilbert16.CleanRoom.Tools.FamilyChartCases
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StoredCenterPaid
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The exact zero chart with the composition of visible charts proved

A completed prefix followed by a visible chart is a visible chart once the
solved rooms are cofinal, and the stored center section holds with the
formula calculus and the selected graph arrays. The exact zero chart then
needs only the far and the bounded center cases, the order one visible chart
and the visible mode of the promotion.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,618–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The exact zero chart from the leaves of the far and the bounded center
cases, the coarse mode of the bounded case, the order one visible chart and
the visible mode of the promotion, given the room of solved charts. -/
theorem exact_zero_of_closed_charts {origin : RootCertificate P A}
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (far : UnboundedVisible origin) (placement : BoundedChartPlacement origin)
    (single : SimpleVisibleChart origin)
    (coarse : BoundedCoarse origin (fun Y j θ => CoarseFamily Y j θ))
    (visible : PromoteVisibleChart origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_calculus_charts positive record zero calculus arrays solved
    (visibleChartComposition_closed solved) far placement single coarse visible

#print axioms exact_zero_of_closed_charts

end Hilbert16.CleanRoom.InductionCases
