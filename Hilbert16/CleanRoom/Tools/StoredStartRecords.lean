import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # A stored start stores its records

Before its first structural change a calculation with a stored start writes a
literal store of every ordinary input of its start. No coordinate change stands
before such a store, so every added ordinary input is a record stored at its
value. Source: `05-elimination.tex:84–98,108–118,254–269,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

/-- A stored start stores every added ordinary input literally.
Source: `05-elimination.tex:84–98,108–118,935–937`. -/
theorem StoredStart.storesRecords {C : Segment X I E} (h : C.StoredStart) : C.StoresRecords := by
  obtain ⟨s, _, zero, _, literal⟩ := h
  intro j _
  obtain ⟨i, hi, d, l, z, hz, at_i⟩ := literal j
  refine ⟨i, d, l, z, at_i, ?_⟩
  have none : (C.changes.take s).filterMap Change.shape = [] := by
    unfold structuralIndex at zero
    exact List.eq_nil_of_length_eq_zero zero
  have empty : (C.changes.take i).filterMap Change.shape = [] := by
    have pre : C.changes.take i = (C.changes.take s).take i := by
      rw [List.take_take, min_eq_left hi.le]
    rw [pre]
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    exact List.filterMap_eq_nil_iff.mp none a (List.mem_of_mem_take ha)
  unfold Change.preserves
  rw [empty]
  show InputPlace.ordinary j.val = InputPlace.ordinary z.val
  rw [hz]

#print axioms StoredStart.storesRecords

end Hilbert16.CleanRoom.Segment
