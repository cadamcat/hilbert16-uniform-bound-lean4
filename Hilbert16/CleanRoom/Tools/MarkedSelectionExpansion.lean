import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Tools.ComparedHistorySuffix
/-! # The corresponding positions of retained chronological instructions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The selected expansion records the actual endpoint position after
each retained instruction, including the initial endpoint. -/
inductive MarkedExpansion : List Instruction → List Instruction → (ℕ → ℕ) → Prop
  | nil : MarkedExpansion [] [] (fun _ => 0)
  | snoc {old new : List Instruction} {pos : ℕ → ℕ} (h : MarkedExpansion old new pos)
      (extra : List Instruction) (select : ∀ j ∈ extra, j = .select) (i : Instruction) :
      MarkedExpansion (old ++ [i]) (new ++ extra ++ [i])
        (fun j => if j ≤ old.length then pos j else (new ++ extra ++ [i]).length)

variable {old new : List Instruction} {pos : ℕ → ℕ}

theorem MarkedExpansion.expanded (h : MarkedExpansion old new pos) : SelectExpanded old new := by
  induction h with
  | nil => exact .nil
  | snoc _ extra select i ih => exact ih.snoc extra select i

theorem MarkedExpansion.first (h : MarkedExpansion old new pos) : pos 0 = 0 := by
  induction h with
  | nil => rfl
  | snoc _ _ _ _ ih => simpa using ih

theorem MarkedExpansion.last (h : MarkedExpansion old new pos) : pos old.length = new.length := by
  cases h with
  | nil => rfl
  | snoc _ _ _ _ => simp

theorem MarkedExpansion.bound (h : MarkedExpansion old new pos) {j : ℕ} (hj : j ≤ old.length) : pos j ≤ new.length := by
  induction h with
  | nil => simp
  | @snoc old new pos h extra select i ih =>
    dsimp only
    split
    · have h := ih (by assumption)
      simp only [List.length_append,List.length_singleton]
      omega
    · exact le_rfl

#print axioms MarkedExpansion.expanded
#print axioms MarkedExpansion.first
#print axioms MarkedExpansion.last
#print axioms MarkedExpansion.bound

end Hilbert16.CleanRoom.Endpoint
