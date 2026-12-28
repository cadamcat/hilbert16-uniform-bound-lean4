import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationInterval
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Limiting equation tuples through the entire replay

The index of a coordinate replacement is attained immediately
before its instruction block. If the index is past the structural
list, there are no equations, even in the final scalar stores.
Source: `05-elimination.tex:319–332,408–418,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {C : Segment Y J D} {V : Segment X I E} {c : Change J.m J.k}

theorem Endpoint.equationAt_none {i : ℕ}
    (absent : ∀ s, E.instructions[i]? = some s → ¬ s.solves) : E.equationAt i = none := by
  unfold equationAt
  cases h : E.path[i]? with
  | none => rfl
  | some p =>
    rw [Option.bind_some]
    apply Position.equationTuple_none
    exact absent _ (by rw [instructions, List.getElem?_map, h]; rfl)

theorem Segment.no_equations (get : C.changes[t]? = some c)
    (absent : ∀ s, D.instructions[C.boundary (t + 1) - 1]? = some s → ¬ s.solves) :
    c.shape.isSome → C.equations (C.structuralIndex t) = [] := by
  intro active
  rw [equations_of_change get active, Endpoint.equationAt_none absent]
  rfl

theorem Segment.structural_change (below : a < C.shape.length) :
    ∃ i < C.changes.length, C.structuralIndex i = a ∧
      ∃ c, C.changes[i]? = some c ∧ c.shape.isSome := by
  suffices ∀ t ≤ C.changes.length, a < C.structuralIndex t →
      ∃ i < t, C.structuralIndex i = a ∧ ∃ c, C.changes[i]? = some c ∧ c.shape.isSome by
    exact this _ le_rfl (by rw [C.structuralIndex_last]; exact below)
  intro t bound
  induction t with
  | zero =>
    simp [structuralIndex]
  | succ t ih =>
    intro lt
    by_cases earlier : a < C.structuralIndex t
    · obtain ⟨i, hi, rest⟩ := ih (by omega) earlier
      exact ⟨i, by omega, rest⟩
    have get := List.getElem?_eq_getElem bound
    have active : (C.changes[t]).shape.isSome := by
      cases eq : (C.changes[t]).shape with
      | none => rw [C.structuralIndex_unchanged get eq] at lt; contradiction
      | some x => rfl
    rw [C.structuralIndex_succ get active] at lt
    exact ⟨t, Nat.lt_succ_self _, by omega, _, get, active⟩

theorem Segment.equations_after {offset : ℕ} {u : ℝ}
    (size : V.shape.length = offset + C.shape.length)
    (entries : ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c → c.shape.isSome →
      V.equations (offset + C.structuralIndex i) =
        (C.equations (C.structuralIndex i)).map (GermTuple.front u)) (a : ℕ) :
    V.equations (offset + a) = (C.equations a).map (GermTuple.front u) := by
  rcases lt_or_ge a C.shape.length with small | last
  · obtain ⟨i, hi, rfl, c, get, active⟩ := structural_change small
    exact entries i hi c get active
  · have old := prefix_equations_empty (C := C) le_rfl (a := a)
      (by rw [C.structuralIndex_last]; exact last)
    have new := prefix_equations_empty (C := V) le_rfl (a := offset + a)
      (by rw [V.structuralIndex_last, size]; omega)
    rw [equations, equations, ← prefixInterval_full, ← prefixInterval_full C, new, old, List.map_nil]

#print axioms Segment.structural_change
#print axioms Segment.equations_after

end Hilbert16.CleanRoom
