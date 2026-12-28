import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Exogenous positions between two structural boundaries

Boundaries with the same structural index have identical lists of
coordinate changes. Equality of the total dimensions then identifies
the ordinary and free blocks separately.
Source: `05-elimination.tex:48–58,84–98,413–418,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n k m : ℕ}

theorem InputPlace.ofIndex_cast {n' k' : ℕ} (hk : k = k') (eq : n + k = n' + k')
    (i : Fin (n + k)) : ofIndex (n := n') (k := k') (Fin.cast eq i) = ofIndex i := by
  have hn : n = n' := by omega
  subst n' k'
  rfl

theorem Change.same_filtered_prefix (cs : List (Change m k)) (i j : ℕ)
    (size : ((cs.take i).filterMap Change.shape).length = ((cs.take j).filterMap Change.shape).length) :
    (cs.take i).filterMap Change.shape = (cs.take j).filterMap Change.shape := by
  have small (i j : ℕ) (le : i ≤ j) (len : ((cs.take i).filterMap Change.shape).length =
      ((cs.take j).filterMap Change.shape).length) :
      (cs.take i).filterMap Change.shape = (cs.take j).filterMap Change.shape := by
    have split : (cs.take j).filterMap Change.shape =
        (cs.take i).filterMap Change.shape ++ ((cs.take j).drop i).filterMap Change.shape := by
      conv => lhs; rw [← List.take_append_drop i (cs.take j), List.filterMap_append]
      rw [List.take_take, min_eq_left le]
    rw [split, List.length_append] at len
    rw [split, List.length_eq_zero_iff.mp (by omega :
      (((cs.take j).drop i).filterMap Change.shape).length = 0), List.append_nil]
  rcases Nat.le_total i j with le | le
  · exact small i j le size
  · exact (small j i le size.symm).symm

variable {T : Type} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E)

theorem Segment.same_shape_atBoundary {i j : ℕ}
    (index : C.structuralIndex i = C.structuralIndex j) :
    (C.atBoundary i).shape = (C.atBoundary j).shape :=
  Change.same_filtered_prefix C.changes i j index

#print axioms Segment.same_shape_atBoundary
#print axioms InputPlace.ofIndex_cast

end Hilbert16.CleanRoom
