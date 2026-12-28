import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ExpandedNearCompletion
import Hilbert16.CleanRoom.Tools.ExpandedNearLibrary
import Hilbert16.CleanRoom.Tools.PromotionFinalFamilyAssembly
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The promotion and floor insertion from relative primitive tests

The relative primitive tests give the permitted numerical floor at
any reached chart and on the chosen physical promotion. The
remaining ordinary recipe is the retest along its finite old
operations. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:593–673,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The same relative primitive completion pays every numerical
floor prescription in the promotion case, including that on the
actual physical reference of its negligible center. -/
theorem promote_of_relative_completion (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared) (complete : RelativePrimitiveCompletion origin.prepared)
    (room : InitialRoom origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) : Promote origin :=
  promote_of_physical_replay (insertFloor_of_relative_occurrences record recorded complete) room
    (relativePrimitiveNearLibrary_of_expanded recorded (expandedNearLibrary_of_realFormal record recorded complete))
    retest

/-- The actual retest along the permitted clock supplies the
initial room, including every prescribed dependent row. -/
theorem initialRoom_of_retestAlong
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) :
    InitialRoom origin.prepared := by
  intro _ I δ R realizes permitted
  exact R.initialRoom_of_retest realizes.1 permitted (retest I) R.addedRowsKept

/-- The relative primitive completion and the finite recipe retest
supply the entire promotion case. -/
theorem promote_of_relative_completion_and_retests (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared) (complete : RelativePrimitiveCompletion origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) : Promote origin :=
  promote_of_relative_completion record recorded complete (initialRoom_of_retestAlong (origin := origin) retest) retest

#print axioms promote_of_relative_completion
#print axioms initialRoom_of_retestAlong
#print axioms promote_of_relative_completion_and_retests

end Hilbert16.CleanRoom.InductionCases
