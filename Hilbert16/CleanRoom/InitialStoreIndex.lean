import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.Retest.PrefixSupport
/-! # Locating the reverse stores before the first selection

Each initial store contributes a single instruction and no change
of coordinates. The first selection separates this list from the
transverse substitution.
Source: `05-elimination.tex:254–281,307–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k d n : ℕ}

private theorem stored_eq {e l : ℕ} (f : PacketFormula d n m k) (g : PacketFormula e l m k)
    (h : Instruction.absorb f = Instruction.absorb g) : Change.store f = Change.store g := by
  cases h
  rfl

theorem initial_store_index (xs ys : List (Change m k))
    (stores : ∀ c ∈ xs, ∃ (d l : ℕ) (f : PacketFormula d l m k), c = .store f)
    (j : ℕ) (bound : j ≤ xs.length) (f : PacketFormula d n m k)
    (read : ((xs ++ .select :: ys).flatMap Change.instructions)[j]? = some (.absorb f)) :
    ((xs ++ .select :: ys).take j).filterMap Change.shape = [] ∧
    (xs ++ .select :: ys)[j]? = some (.store f) := by
  induction xs generalizing j with
  | nil =>
    have : j = 0 := Nat.eq_zero_of_le_zero bound
    subst j
    simp [Change.instructions] at read
  | cons c xs ih =>
    obtain ⟨e, l, g, rfl⟩ := stores c List.mem_cons_self
    cases j with
    | zero =>
      simp only [List.cons_append, List.flatMap_cons, Change.instructions,
        List.getElem?_cons_zero, Option.some.injEq] at read
      exact ⟨rfl, congrArg some (stored_eq g f read)⟩
    | succ j =>
      simp only [List.cons_append, List.flatMap_cons, Change.instructions,
        List.getElem?_cons_succ] at read
      obtain ⟨zero, eq⟩ := ih (fun c hc => stores c (List.mem_cons_of_mem _ hc)) j
        (Nat.le_of_succ_le_succ bound) read
      simpa only [List.cons_append, List.take_succ_cons, List.filterMap_cons, Change.shape,
        List.getElem?_cons_succ] using And.intro zero eq

theorem reverse_store_index (depth : ℕ) (xs ys : List (Change m k))
    (stores : ∀ c ∈ xs, ∃ (d l : ℕ) (f : PacketFormula d l m k), c = .store f)
    (size : ℕ) (seq : List (Change m k))
    (shape : seq = reverseBlock n d m k depth ++ xs ++ .select :: ys)
    (seen : ∀ i < size, ∃ (e l : ℕ) (f : PacketFormula e l m k),
      (seq.flatMap Change.instructions)[d + i]? = some (.absorb f))
    {i e l : ℕ} (hi : i < size) (g : PacketFormula e l m k)
    (read : (seq.flatMap Change.instructions)[d + i]? = some (.absorb g)) :
    (seq.take (d + i)).filterMap Change.shape = [] ∧ seq[d + i]? = some (.store g) := by
  subst seq
  let all := reverseBlock n d m k depth ++ xs
  have count : all.length = d + xs.length := by simp [all, reverseBlock]
  have entries : ∀ c ∈ all, ∃ (d l : ℕ) (f : PacketFormula d l m k), c = .store f := by
    intro c hc
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp left
      exact ⟨_, _, _, rfl⟩
    · exact stores c right
  have enough : size ≤ xs.length := by
    by_contra! h
    obtain ⟨e', l', f, atEnd⟩ := seen xs.length h
    have eq := (initial_store_index all ys entries _ count.ge f atEnd).2
    rw [← count, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at eq
    cases Option.some.inj eq
  exact initial_store_index all ys entries _ (by omega) g read

#print axioms initial_store_index
#print axioms reverse_store_index

end Hilbert16.CleanRoom
