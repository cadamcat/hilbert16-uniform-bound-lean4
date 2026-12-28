import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.Tools.ExpandedNearCompletion
import Hilbert16.CleanRoom.Tools.ExpandedNearLibrary
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearReal
import Hilbert16.CleanRoom.Tools.RelativeOccurrenceClocks
import Hilbert16.CleanRoom.Tools.RootOccurrenceReceipt
/-! # Completion of the relative primitive insertion

The two actual eligible tests of the original root presentation
have already supplied the real and formal comparisons. Their
commuting retained positions and selected common real anchors
also identify the actual primitive occurrences. This completes
the test before replaying any ordinary operation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–673`,
`11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected common-root occurrence comparison on the common
admitted real room of two primitive histories. -/
def RelativeLeafCompletion (source : RootCertificate P A) : Prop :=
  ∀ (D J : Endpoint source) (p : Retention D J) (clock : ℕ → ℕ),
    D.path = [] → J.path = [] → p.Passive → p.SameStage clock → p.CommonRealNear →
    p.CommonRootOccurrenceTests → p.relativePair

/-- Each actual relative primitive pair follows from the two
selected original root tests on the common real clock. -/
theorem relativeLeafCompletion : RelativeLeafCompletion source := by
  intro D J p clock empty empty' passive same near tests
  obtain ⟨pos,_,r,s,node,free,ord,eraseD,eraseJ,old,new⟩ := tests
  exact p.relativePair_of_rootPairs r s node ord free eraseD eraseJ old new clock same

/-- The relative primitive test is complete, including the actual
occurrence pair and its common real erasure. -/
theorem relativePrimitiveCompletion : RelativePrimitiveCompletion source := by
  intro D J p clock empty empty' passive same near tests
  exact p.primitive_of_relativePair empty empty' passive clock same
    (relativeLeafCompletion D J p clock empty empty' passive same near tests)

/-- Every permitted numerical floor has its relative primitive
chart on the common ordinary neighborhood and selected clock. -/
theorem relativePrimitiveNearLibrary (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source) :
    RelativePrimitiveNearLibrary source :=
  relativePrimitiveNearLibrary_of_expanded recorded
    (expandedNearLibrary_of_realFormal record recorded relativePrimitiveCompletion)

namespace InductionCases

/-- Realize every numerical floor on every reached chart. The
primitive flag is tested before the old ordinary operations;
its unit slice survives their earlier free-input corrections. -/
theorem insertFloor (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source) : InsertFloor source :=
  insertFloor_of_relative_occurrences record recorded relativePrimitiveCompletion

#print axioms insertFloor

end InductionCases

#print axioms relativeLeafCompletion
#print axioms relativePrimitiveCompletion
#print axioms relativePrimitiveNearLibrary

end Hilbert16.CleanRoom
