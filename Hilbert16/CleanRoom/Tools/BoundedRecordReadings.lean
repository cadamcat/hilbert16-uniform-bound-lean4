import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
/-! # Actual stored readings of bounded added coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E D : Endpoint source}

/-- The bounded added coordinates have positive readings at every
completed boundary and stored scalar readings at the terminal
chart, so a later exact continuation can still read them. -/
structure AddedReadings (C : Segment X I E) : Prop where
  stored : ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
    C.earlier.Stores (.ordinary i)
  boundary : ∀ j ≤ C.changes.length, ∀ i : Fin I.n,
    Fin.castAdd I.k i ∉ range C.retention.position →
    (C.atBoundary j).boundedOutput (Fin.castAdd I.k i)

theorem AddedReadings.of_plain (C : Segment X X E) (plain : C.Plain) :
    C.AddedReadings := by
  have none (i : Fin X.n) : Fin.castAdd X.k i ∈ range C.retention.position := by
    rw [plain.1]
    exact ⟨_,Retention.identity_position X _⟩
  exact ⟨fun i h => (h (none i)).elim,fun j hj i h => (h (none i)).elim⟩

set_option backward.isDefEq.respectTransparency false in
/-- The reading of every formerly added coordinate survives a
plain continuation. The earlier completed boundaries keep their
own readings, and later boundaries inherit the original stored slot. -/
theorem AddedReadings.extend_plain {C : Segment X I E} (h : C.AddedReadings)
    (S : Segment E E D) (plain : S.Plain) : (C.extend S).AddedReadings := by
  let V := C.extend S
  refine ⟨fun i hi => (h.stored i hi).extend S.earlier,?_⟩
  intro a ha i outside
  by_cases le : a ≤ C.changes.length
  · have eq : C.stage a = V.stage a := (C.extend_stage S le).symm
    let B := C.atBoundary a
    have read := h.boundary a le i outside
    have listing : B.changes=V.changes.take a := by
      change C.changes.take a=V.changes.take a
      rw [Segment.extend_changes,List.take_append_of_le_length le]
    have transport {D' : Endpoint source} (Q : Segment X I D') (eq : D'=V.stage a)
        (ret : Q.retention=V.retention) (clock : Q.clock=V.clock)
        (list : Q.changes=V.changes.take a)
        (read : Q.boundedOutput (Fin.castAdd I.k i)) :
        (V.atBoundary a).boundedOutput (Fin.castAdd I.k i) := by
      subst D'
      rw [← V.atBoundary_unique a Q ret clock list]
      exact read
    exact transport B eq rfl rfl listing read
  · obtain ⟨q,rfl⟩ : ∃ q, a=C.changes.length+q := ⟨a-C.changes.length,by omega⟩
    have eq : V.stage (C.changes.length+q) = S.stage q := C.extend_stage_tail S q
    have store : (V.earlier_stage (C.changes.length+q)).Stores (.ordinary i) := by
      have transfer {U W : Endpoint source} (e : U=W) (old : I.Earlier U) (new : I.Earlier W)
          (h : new.Stores (.ordinary i)) : old.Stores (.ordinary i) := by subst W; exact h
      exact transfer eq _ _ ((h.stored i outside).extend (S.earlier_stage q))
    exact (V.atBoundary (C.changes.length+q)).boundedOutput_of_store i store

#print axioms AddedReadings.of_plain
#print axioms AddedReadings.extend_plain

end Hilbert16.CleanRoom.Segment
