import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The structural position of the prescribed promotion

The stored reverse polynomials and the selection precede the
opening but add no structural positions. Every change paired to
a center change is strictly later. This distinguishes the initial
residual derivative from the one after a transverse solve.
Source: `05-elimination.tex:138–155,233–262,295–332,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}

theorem Chronological.insertion (chron : R.Chronological V) :
    (∃ j s, V.changes[j]? = some (R.mode.withStored s) ∧ V.structuralIndex j = 0) ∧
    C.shape.length < V.shape.length := by
  obtain ⟨_, _, depth, extra, perm, rest, _, changes, only, _, lifted⟩ := chron
  let initial := reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra
  have none : initial.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp left
      cases eq
    · have h := only _ right
      cases c <;> first | exact False.elim h | cases eq
  have build (s : ℕ) (eq : V.changes = initial ++ R.mode.withStored s :: (perm ++ rest)) :
      V.changes[initial.length]? = some (R.mode.withStored s) ∧
      V.structuralIndex initial.length = 0 ∧ C.shape.length < V.shape.length := by
    refine ⟨?_, ?_, ?_⟩
    · rw [eq, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · rw [Segment.structuralIndex, eq, List.take_left, none]
      rfl
    · have pair : C.shape.length = (rest.filterMap Change.shape).length := lifted.length_eq
      rw [pair, Segment.shape, eq, List.filterMap_append, none, List.nil_append,
        ← List.cons_append, List.filterMap_append, List.length_append]
      cases R.mode <;> simp [Transverse.withStored, Change.shape, Nat.add_comm]
  obtain ⟨atIndex, zero, count⟩ := build _ changes
  exact ⟨⟨_, _, atIndex, zero⟩, count⟩

theorem Chronological.paired_positive (chron : R.Chronological V) {i j : ℕ}
    (paired : V.structuralIndex j + C.shape.length = C.structuralIndex i + V.shape.length) :
    0 < V.structuralIndex j := by
  have := chron.insertion.2
  omega

#print axioms Chronological.insertion
#print axioms Chronological.paired_positive

end Hilbert16.CleanRoom.LiftRequest
