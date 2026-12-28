import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Indexing estimates by actual replacements

An index in the structural list identifies at most one replacement.
Thus the choices of powers and output orders for the intermediate
layouts can be made on that list. Initial stores and subsequent
repetitions of a position do not require new entries.
Source: `05-elimination.tex:408–435,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E)

def Replaces (j : ℕ) : Prop :=
  ∃ c, C.changes[j]? = some c ∧ c.shape.isSome

theorem replaces_positive {j : ℕ} (h : C.Replaces j) : 0 < C.structuralIndex (j + 1) := by
  obtain ⟨_, step, active⟩ := h
  rw [C.structuralIndex_succ step active]
  exact Nat.succ_pos _

theorem replaces_strict {j l : ℕ} (next : C.Replaces l) (lt : j < l) :
    C.structuralIndex (j + 1) < C.structuralIndex (l + 1) := by
  obtain ⟨_, step, active⟩ := next
  rw [C.structuralIndex_succ step active]
  exact Nat.lt_succ_of_le (C.boundaries_mono lt).2

theorem replaces_unique {j l : ℕ} (hj : C.Replaces j) (hl : C.Replaces l)
    (same : C.structuralIndex (j + 1) = C.structuralIndex (l + 1)) : j = l := by
  rcases lt_trichotomy j l with lt | eq | gt
  · exact ((C.replaces_strict hl lt).ne same).elim
  · exact eq
  · exact ((C.replaces_strict hj gt).ne same.symm).elim

theorem assign_replacements {α : Type} (initial last : α) (nonempty : 0 < C.shape.length)
    (test : ℕ → α → Prop) (margin : α → Prop) (paid : margin last)
    (atStep : ∀ j, j + 1 < C.changes.length → C.Replaces j →
      ∃ v, test j v ∧ margin v ∧ (C.structuralIndex (j + 1) = C.shape.length → v = last)) :
    ∃ assign : ℕ → α, assign 0 = initial ∧ assign C.shape.length = last ∧
      (∀ a, 0 < a → margin (assign a)) ∧
      ∀ j, j + 1 < C.changes.length → C.Replaces j → test j (assign (C.structuralIndex (j + 1))) := by
  classical
  let use (a : ℕ) := ∃ j, j + 1 < C.changes.length ∧ C.Replaces j ∧
    C.structuralIndex (j + 1) = a
  have chooseAt (a : ℕ) : ∃ v, margin v ∧ (a = C.shape.length → v = last) ∧
      ∀ j, j + 1 < C.changes.length → C.Replaces j → C.structuralIndex (j + 1) = a → test j v := by
    by_cases h : use a
    · obtain ⟨j, hj, rep, rfl⟩ := h
      obtain ⟨v, t, m, eq⟩ := atStep j hj rep
      exact ⟨v, m, eq, fun l _ active e => (C.replaces_unique rep active e.symm) ▸ t⟩
    · exact ⟨last, paid, fun _ => rfl, fun j hj rep eq => (h ⟨j, hj, rep, eq⟩).elim⟩
  choose v ok endValue fits using chooseAt
  refine ⟨fun a => if a = 0 then initial else v a, by simp, ?_, ?_, ?_⟩
  · simp only [ite_eq_right nonempty.ne', endValue _ rfl]
  · intro a ha
    simp only [ite_eq_right ha.ne']
    exact ok a
  · intro j hj rep
    simp only [ite_eq_right (C.replaces_positive rep).ne']
    exact fits _ j hj rep rfl

#print axioms replaces_unique
#print axioms assign_replacements

end Hilbert16.CleanRoom.Segment
