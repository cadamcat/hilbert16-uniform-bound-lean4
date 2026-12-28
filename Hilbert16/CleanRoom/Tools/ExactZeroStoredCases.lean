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
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ExactZeroFamilyCases
import Hilbert16.CleanRoom.Tools.PromotionFamilyModes
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredThicknessFamily
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The exact zero chart from the stored center section

The thickness at a visible leading monomial is built on the stored center
section of the projected center; the regimes before a solve enter the room
of the solved chart. What
remains are the bounded and the unbounded center cases and the promotion,
with the coarse family as the coarse assertion.
Source: `05-elimination.tex:618–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}

/-- The exact zero chart from the bounded and unbounded center cases and
the promotion in the family form, given the stored center section and the
room of solved charts. -/
theorem exact_zero_of_stored_cases (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared) (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (stored : StoredCenterSection origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (bounded : BoundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (large : UnboundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (promote : PromoteWith origin (fun Y j θ => CoarseFamily Y j θ)) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_family_cases positive record recorded zero calculus arrays bounded large promote
    (thickness_family_of_stored origin arrays stored solved)

/-- The exact zero chart from the bounded and unbounded center cases and the
visible mode of the promotion in the family form, given the stored center
section and the room of solved charts. -/
theorem exact_zero_of_stored_visible_cases (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared) (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (stored : StoredCenterSection origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared)
    (bounded : BoundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (large : UnboundedWith origin (fun Y j θ => CoarseFamily Y j θ))
    (visible : PromoteVisibleFamily origin) : Nonempty (ExactZeroChart P A) :=
  exact_zero_of_stored_cases positive record recorded zero calculus arrays stored solved bounded large
    (promote_family_of_visible origin visible)

#print axioms exact_zero_of_stored_cases
#print axioms exact_zero_of_stored_visible_cases

end Hilbert16.CleanRoom.InductionCases
