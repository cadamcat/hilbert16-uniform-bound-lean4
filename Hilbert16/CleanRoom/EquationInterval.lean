import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The unique possible equation in a structural interval

Only the last instruction of a change can solve an equation.
Every solve advances the structural index. Earlier stores and
the final tail of the history contribute no equation tuples.
Source: `05-elimination.tex:319–332,408–418,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {c : Change I.m I.k}

theorem inside_equations (get : C.changes[t]? = some c) :
    (C.inside t).filterMap Position.equationTuple =
        (E.equationAt (C.boundary (t + 1) - 1)).toList ∧
      (c.shape = none → (C.inside t).filterMap Position.equationTuple = []) := by
  obtain ⟨xs, last, eq, _, active⟩ := c.instructions_split
  have len := C.boundary_succ get
  rw [eq, List.length_append, List.length_singleton, ← Nat.add_assoc] at len
  have step := C.instruction_inside (a := C.boundary t + xs.length) get (by omega) (by omega)
  rw [Nat.add_sub_cancel_left, eq, List.getElem?_append_right le_rfl, Nat.sub_self] at step
  change _ = some last at step
  obtain ⟨p, endPos, read, _, _⟩ := Endpoint.positions_one step
  have path : E.path[C.boundary t + xs.length]? = some p := by
    have h := E.positions_get (C.boundary t + xs.length) (show 0 < 1 from Nat.one_pos)
    rw [endPos, Nat.add_zero] at h
    exact h.symm
  have empty : (E.positions (C.boundary t) xs.length).filterMap Position.equationTuple = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun g hg => ?_
    obtain ⟨q, hq, found⟩ := List.mem_filterMap.mp hg
    obtain ⟨j, seen⟩ := List.mem_iff_getElem?.mp hq
    have lt := (List.getElem?_eq_some_iff.mp seen).choose
    have hj : j < xs.length := lt.trans_le (List.length_take_le _ _)
    rw [E.positions_get _ hj] at seen
    have ins : E.instructions[C.boundary t + j]? = some q.instruction := by
      rw [Endpoint.instructions, List.getElem?_map, seen]; rfl
    have before := C.interior_step (List.getElem?_eq_some_iff.mp get).choose
      (Nat.le_add_right _ _) (by omega : C.boundary t + j + 1 < C.boundary (t + 1)) ins
    rw [Position.equationTuple_none before.2.2] at found
    contradiction
  rw [C.inside_positions get, eq, List.length_append, List.length_singleton,
    E.positions_split, endPos, List.filterMap_append, empty, List.nil_append,
    len, Nat.add_sub_cancel, Endpoint.equationAt, path, Option.bind_some]
  constructor
  · cases h : p.equationTuple <;> simp [h]
  · intro no
    have absent : ¬ p.instruction.solves := by
      intro h
      rw [read] at h
      have := active h
      simp [no] at this
    simp [Position.equationTuple_none absent]

theorem prefix_equations_empty (ht : t ≤ C.changes.length) (large : C.structuralIndex t ≤ a) :
    (C.prefixInterval t a).filterMap Position.equationTuple = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have step := List.getElem?_eq_getElem ht
    have prev := (C.boundaries_mono (Nat.le_succ t)).2.trans large
    rw [prefixInterval_succ, List.filterMap_append, ih (Nat.le_of_succ_le ht) prev, List.nil_append]
    split
    · rename_i eq
      apply (inside_equations step).2
      cases h : (C.changes[t]).shape with
      | none => rfl
      | some shape =>
        rw [C.structuralIndex_succ step (by rw [h]; rfl)] at large
        omega
    · rfl

theorem equations_of_change (get : C.changes[t]? = some c) (active : c.shape.isSome) :
    C.equations (C.structuralIndex t) = (E.equationAt (C.boundary (t + 1) - 1)).toList := by
  have ht := (List.getElem?_eq_some_iff.mp get).choose
  have after : ∀ l, t + 1 ≤ l →
      C.prefixInterval l (C.structuralIndex t) = C.prefixInterval (t + 1) (C.structuralIndex t) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      have lt := (C.boundaries_mono hl).2
      rw [C.structuralIndex_succ get active] at lt
      rw [prefixInterval_succ, ite_eq_right (by omega : C.structuralIndex l ≠ C.structuralIndex t),
        List.append_nil, ih]
  rw [equations, ← prefixInterval_full, after _ ht, prefixInterval_succ, ite_eq_left rfl,
    List.filterMap_append, prefix_equations_empty ht.le le_rfl, List.nil_append]
  exact (inside_equations get).1

#print axioms inside_equations
#print axioms prefix_equations_empty
#print axioms equations_of_change

end Hilbert16.CleanRoom.Segment
