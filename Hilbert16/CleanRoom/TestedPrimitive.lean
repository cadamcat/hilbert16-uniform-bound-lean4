import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The primitive comparison on a realized extension

The starting expressions and their real comparison come from the
same computed test as the extended chart.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {pos : P.Positive}
  {record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)}
  (R : FloorPlan (atRoot source pos record))
  (ok : (Refinement.retest source R.extension R.free).isSome)
  (rows : Rows R.extension (fun _ _ => True))

set_option maxHeartbeats 1500000 in
theorem tested_primitive :
    (R.rootRetention ok rows).Primitive (Refinement.clock source R.extension R.free ok) := by
  have test := Refinement.tested source R.extension R.free ok
  have built := (Refinement.rebuilt source R.extension R.free ok).choose_spec.choose_spec
  have expr := built.2.2.2.2.2.2
  refine ⟨rfl,rfl,⟨R.retained,R.centered⟩,R.starts_same ok rows,
    ((Refinement.retest source R.extension R.free).get ok).2.1,
    (fun x hx _ => (test.2.2.1 x hx).2.1), ?_⟩
  exact Or.inl ⟨rfl,rfl,expr.choose_spec.2⟩

def firstIndex : ℕ :=
  (Refinement.tested source R.extension R.free ok).2.2.2.2.2.2.2.choose

theorem first_point (a : ℕ) :
    (R.initial ok rows).anchors.point a = Refinement.point R.extension (a + R.firstIndex ok) :=
  (Refinement.tested source R.extension R.free ok).2.2.2.2.2.2.2.choose_spec.choose_spec.1 a

#print axioms tested_primitive
#print axioms first_point

end Hilbert16.CleanRoom.FloorPlan
