import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.StoredRecordReads
/-! # Stored inputs are bounded outputs of every continuation

An input which a change stores while it is unchanged is a bounded output of the
calculation, and of every calculation whose changes continue those changes.
Source: `05-elimination.tex:84–98,233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

/-- An input which a change stores while it is unchanged is a bounded output of
the calculation. -/
theorem boundedOutput_of_kept_store {X I E : Endpoint source} (C : Segment X I E) {t d l : ℕ}
    {z : Fin l} (changeAt : C.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (i : Fin I.n) (kept : Change.preserves (C.changes.take t) (.ordinary i) (.ordinary z)) :
    C.boundedOutput (Fin.castAdd I.k i) :=
  C.boundedOutput_of_last _ ((C.atBoundary C.changes.length).boundedOutput_of_store i
    (C.stored_after_store changeAt i kept (List.getElem?_eq_some_iff.mp changeAt).1))

/-- A store of a list is a store of every continuation of the list. -/
theorem boundedOutput_of_kept_store_prefix {X I E E' : Endpoint source} (C : Segment X I E)
    (C' : Segment X I E') (pre : ∃ rest, C'.changes = C.changes ++ rest) {t d l : ℕ}
    {z : Fin l} (changeAt : C.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (i : Fin I.n) (kept : Change.preserves (C.changes.take t) (.ordinary i) (.ordinary z)) :
    C'.boundedOutput (Fin.castAdd I.k i) := by
  obtain ⟨rest,eq⟩ := pre
  have ht : t < C.changes.length := (List.getElem?_eq_some_iff.mp changeAt).1
  have changeAt' : C'.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)) := by
    rw [eq,List.getElem?_append_left ht]
    exact changeAt
  have kept' : Change.preserves (C'.changes.take t) (.ordinary i) (.ordinary z) := by
    rw [eq,List.take_append_of_le_length ht.le]
    exact kept
  exact C'.boundedOutput_of_kept_store changeAt' i kept'

end Segment

#print axioms Segment.boundedOutput_of_kept_store
#print axioms Segment.boundedOutput_of_kept_store_prefix

end Hilbert16.CleanRoom
