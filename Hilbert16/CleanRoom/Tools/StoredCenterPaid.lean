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
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ExactZeroStoredCases
import Hilbert16.CleanRoom.Tools.FamilyChartCases
import Hilbert16.CleanRoom.Tools.PromotionFamilyModes
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StoredCenterSectionHolds
import Hilbert16.CleanRoom.Tools.StoredThicknessFamily
import Hilbert16.CleanRoom.Tools.ThicknessFamilyCases
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The exact zero chart with the stored center section proved

The stored center section holds for every root certificate with the formula
calculus and the selected graph arrays, so the thickness at a visible leading
monomial and the exact zero chart no longer take it as a hypothesis.
Source: `05-elimination.tex:84–98,254–269,618–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The thickness at a visible leading monomial from the formula calculus,
the selected graph arrays and the room of solved charts. -/
theorem thickness_family_of_calculus (origin : RootCertificate P A)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared) :
    ThicknessFamilyVisibleLeading origin :=
  thickness_family_of_stored origin arrays (storedCenterSection calculus arrays) solved

/-- The exact zero chart from the bounded and unbounded center cases and
the promotion in the family form, given the room of solved charts. -/
theorem exact_zero_of_calculus_cases {origin : RootCertificate P A} (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (bounded : BoundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (large : UnboundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (promote : PromoteWith origin (fun Y j θ => CoarseFamily Y j θ)) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_stored_cases positive record recorded zero calculus arrays (storedCenterSection calculus arrays) solved
    bounded large promote

/-- The exact zero chart from the bounded and unbounded center cases and the
visible mode of the promotion in the family form, given the room of solved
charts. -/
theorem exact_zero_of_calculus_visible_cases {origin : RootCertificate P A} (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (bounded : BoundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (large : UnboundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (visible : PromoteVisibleFamily origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_stored_visible_cases positive record recorded zero calculus arrays (storedCenterSection calculus arrays)
    solved bounded large visible

/-- The exact zero chart from the leaves of the two visible center cases, the
coarse mode of the bounded case, the order one visible chart and the visible
mode of the promotion, given the room of solved charts. -/
theorem exact_zero_of_calculus_charts {origin : RootCertificate P A}
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (compose : VisibleChartComposition origin) (far : UnboundedVisible origin)
    (placement : BoundedChartPlacement origin) (single : SimpleVisibleChart origin)
    (coarse : BoundedCoarse origin (fun Y j θ => CoarseFamily Y j θ))
    (visible : PromoteVisibleChart origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_family_charts positive record zero calculus arrays (storedCenterSection calculus arrays) solved
    compose far placement single coarse visible

#print axioms thickness_family_of_calculus
#print axioms exact_zero_of_calculus_cases
#print axioms exact_zero_of_calculus_visible_cases
#print axioms exact_zero_of_calculus_charts

end Hilbert16.CleanRoom.InductionCases
