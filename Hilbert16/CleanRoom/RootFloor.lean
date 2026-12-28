import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.RootMatching
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The inserted numerical floor at the primitive chart

The test of the primitive expression on the selected extension
already includes its added ordinary rows. Use the same test to
obtain the initial chart and its common clock.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:593–605,636–649`. -/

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

include ok in
/-- The matched realization at the starting chart. The primitive test
itself supplies its power room. -/
theorem matched_from_insertion (rows : Rows R.extension (fun _ _ => True))
    (limit : Tendsto R.value atTop (nhds 0)) :
    R.Permitted (Segment.identity (atRoot source pos record)) [] :=
  R.of_root_test ok (primitiveRows.of_added rows
    (Refinement.tested source R.extension R.free ok).2.2.2.1.2)
    (addedSlice.room (Refinement.tested_slice source R.extension R.free ok) strictMono_id limit)

variable (source pos record) (δ : NumericalWidth)

def inserted : FloorPlan (atRoot source pos record) :=
  (at_completed (Segment.identity (atRoot source pos record)) δ id strictMono_id).choose

theorem inserted_specs :
    let Q := inserted source pos record δ
    Q.Realizes (Segment.identity (atRoot source pos record)) δ ∧
    (∀ a, Q.value a = δ.value ((Segment.identity (atRoot source pos record)).clock
      (Q.extension.subsequence a))) ∧ Rows Q.extension (fun _ _ => True) :=
  (at_completed (Segment.identity (atRoot source pos record)) δ id strictMono_id).choose_spec.choose_spec.2.2.2

theorem exists_matched
    (test : (Refinement.retest source (inserted source pos record δ).extension
      (inserted source pos record δ).free).isSome) :
    ∃ Q : FloorPlan (atRoot source pos record),
      Q.Realizes (Segment.identity (atRoot source pos record)) δ ∧
      Q.Permitted (Segment.identity (atRoot source pos record)) [] ∧
      ∀ a, Q.value a = δ.value ((Segment.identity (atRoot source pos record)).clock
        (Q.extension.subsequence a)) := by
  obtain ⟨value,exactValue,rows⟩ := inserted_specs source pos record δ
  exact ⟨inserted source pos record δ,value,matched_from_insertion _ test rows value.1,exactValue⟩

#print axioms matched_from_insertion
#print axioms inserted_specs
#print axioms exists_matched

end Hilbert16.CleanRoom.FloorPlan
