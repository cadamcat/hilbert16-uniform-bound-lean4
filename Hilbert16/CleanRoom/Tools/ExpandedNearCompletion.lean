import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ExpandedNearLibrary
import Hilbert16.CleanRoom.Tools.ExpandedRealFormalTest
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearReal
import Hilbert16.CleanRoom.Tools.RootOccurrenceReceipt
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The remaining primitive occurrence comparison for successive insertions

Both actual tests preserve the same original occurrence tree and
ordinary germ recipes on eligible primitive extensions. With the relative occurrence
comparison on these actual tests, the prescribed width is realized
on every reached chart. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The relative primitive occurrence proof uses the actual selected
common-root occurrence tests and the relative real/formal receipt.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:1038–1051`. -/
def RelativePrimitiveCompletion (source : RootCertificate P A) : Prop :=
  ∀ (D J : Endpoint source) (p : Retention D J) (clock : ℕ → ℕ),
    D.path = [] → J.path = [] → p.Passive → p.SameStage clock → p.CommonRealNear →
    p.CommonRootOccurrenceTests → p.Primitive clock

/-- The relative tests' real, positive and formal parts are already
realized on the permitted composite flag. The occurrence proof is
read on that very pair of primitive endpoints. -/
theorem expandedNearLibrary_of_realFormal (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source)
    (complete : RelativePrimitiveCompletion source) : ExpandedPrimitiveNearLibrary source := by
  intro pos S free prior ok D W next allowed
  have real := Refinement.relative_real_formal_of_eligible pos S free prior ok record recorded W next allowed
  obtain ⟨U,Z,B,H,g,s,t,empty,empty',passive,same,near,occurrences,positive,node,fre,ord,strict,time,points,added,slice⟩ := real
  exact ⟨U,Z,B,H,g,s,t,complete _ _ g s empty empty' passive same near occurrences,
    near,node,fre,ord,strict,time,points,added,slice⟩

/-- The relative occurrence comparison suffices for the
entire active floor assertion. -/
theorem InductionCases.insertFloor_of_relative_occurrences (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests source) (complete : RelativePrimitiveCompletion source) :
    InductionCases.InsertFloor source :=
  InductionCases.insertFloor_of_expandedNearLibrary recorded (expandedNearLibrary_of_realFormal record recorded complete)

#print axioms expandedNearLibrary_of_realFormal
#print axioms InductionCases.insertFloor_of_relative_occurrences

end Hilbert16.CleanRoom
