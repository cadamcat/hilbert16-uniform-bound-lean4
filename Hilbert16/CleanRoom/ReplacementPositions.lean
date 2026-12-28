import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The order of replacements and of stored inputs

The chronological list may lengthen between successive coordinate
replacements. The position in the structural list is unchanged there.
The scalar stores made before any replacement remain available at
every positive structural index.
Source: `05-elimination.tex:48–58,254–269,408–418,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E)

theorem structuralIndex_unchanged {j : ℕ} {c : Change I.m I.k}
    (hc : C.changes[j]? = some c) (no : c.shape = none) :
    C.structuralIndex (j + 1) = C.structuralIndex j := by
  have empty : [c].filterMap Change.shape = [] := by simp [no]
  rw [structuralIndex, List.take_add_one, hc, Option.toList_some, List.filterMap_append,
    empty, List.append_nil]
  rfl

theorem boundaries_mono {j l : ℕ} (le : j ≤ l) :
    C.boundary j ≤ C.boundary l ∧ C.structuralIndex j ≤ C.structuralIndex l := by
  let rest := (C.changes.take l).drop j
  have split : C.changes.take l = C.changes.take j ++ rest := by
    have e := List.take_append_drop j (C.changes.take l)
    rw [List.take_take, Nat.min_eq_left le] at e
    exact e.symm
  unfold boundary structuralIndex
  rw [split, List.flatMap_append, List.filterMap_append, List.length_append, List.length_append]
  omega

theorem stage_mono {j l : ℕ} (le : j ≤ l) : (C.stage j).Earlier (C.stage l) :=
  E.atStep_mono (C.boundaries_mono le).1 (C.boundary_le l)

theorem stored_at_positive {s : ℕ} (start : C.structuralIndex s = 0)
    (stored : (C.earlier_stage s).StoresOrdinary) {j : ℕ} (pos : 0 < C.structuralIndex j) :
    (C.earlier_stage j).StoresOrdinary := by
  have le : s ≤ j := le_of_not_gt fun lt =>
    pos.not_ge ((C.boundaries_mono lt.le).2.trans_eq start)
  exact stored.extend (C.stage_mono le)

#print axioms structuralIndex_unchanged
#print axioms boundaries_mono
#print axioms stage_mono
#print axioms stored_at_positive

end Hilbert16.CleanRoom.Segment
