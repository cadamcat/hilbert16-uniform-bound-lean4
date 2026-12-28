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
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.SelectedLeadingFamily
import Hilbert16.CleanRoom.Tools.SimpleThicknessFamily
import Hilbert16.CleanRoom.Tools.ThicknessFamilyCases
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The exact zero chart from the open cases of the coarse family

The induction is run with the coarse family as its coarse assertion.
The order one thickness, the immediate exit and the thickness case at a
negligible leading monomial are proved for the family; the retest along
a matching comes from the pure selected graph arrays. What remains are
the bounded and the unbounded center cases, the promotion, and the
geometry of the thickness at a visible leading monomial.
Source: `05-elimination.tex:618–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}

/-- The exact zero chart from the four open cases of the coarse family. -/
theorem exact_zero_of_family_cases (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared) (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (bounded : BoundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (large : UnboundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (promote : PromoteWith origin (fun Y j θ => CoarseFamily Y j θ))
    (geometry : ThicknessFamilyVisibleLeading origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_cases_with positive record recorded zero calculus
    (fun I J p => retestAlong_of_pureSelectedGraphArrays calculus arrays I J p)
    (simple_thickness_family origin arrays) (immediate_family origin) bounded large promote
    (thickness_family_of_visible_leading origin (selected_leading_family origin.prepared) geometry)

#print axioms exact_zero_of_family_cases

end Hilbert16.CleanRoom.InductionCases
