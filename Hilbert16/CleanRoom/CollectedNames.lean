import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredValues
/-! # Collected exponents through the chronological table

A slot naming a pure monomial records one of the collected
exponents of the formula that wrote it. A reverse Taylor sum
is stored as a whole value and supplies no pure monomial name.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {P : Space m → Prop} {f : PacketFormula d n m k}
  {α : Space m} {known : ℕ → Option (Space m)}

theorem PacketFormula.pure_product (read : f.pureExponent known = some α) :
    (α, []) ∈ (f.expose known).products := by
  induction f generalizing α with
  | base i =>
    change known i.val = some α at read
    simp [expose, read, products]
  | monomial γ =>
    obtain rfl : γ = α := Option.some.inj read
    exact List.mem_singleton_self _
  | mul v w left right =>
    rw [pureExponent] at read
    obtain ⟨x, hx, tail⟩ := from_bind read
    obtain ⟨y, hy, eq⟩ := from_bind tail
    obtain rfl : x + y = α := Option.some.inj eq
    rw [expose, products]
    exact List.mem_flatMap.mpr ⟨_, left hx, List.mem_map.mpr ⟨_, right hy, rfl⟩⟩
  | _ => simp [pureExponent] at read

theorem PacketFormula.allTerms.named (h : f.allTerms P known)
    (read : f.pureExponent known = some α) : P α :=
  h _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, pure_product read, rfl⟩))

namespace Factors

def reads (P : Space m → Prop) (known : ℕ → Option (Space m)) : Prop :=
  ∀ i γ, known i = some γ → P γ

def collectedAt (P : Space m → Prop) (known : ℕ → Option (Space m)) : Instruction → Prop
  | .absorb (m := M) f =>
      ∀ same : M = m, ∀ γ ∈ (f.expose (fun i =>
        (known i).map (fun ν => ν ∘ Fin.cast same))).exponents, P (γ ∘ Fin.cast same.symm)
  | _ => True

theorem reads.remembered {u : Instruction} (old : reads P known) (paid : collectedAt P known u) :
    reads P (remember known u) := by
  cases u with
  | @absorb d n M k g =>
    rw [remember]
    split
    · next eq =>
      subst M
      rw [PacketFormula.pureExponent_reindex]
      intro i γ found
      by_cases last : i = d
      · subst i
        rw [Function.update_self] at found
        have agree : (fun i => (known i).map (fun ν => ν ∘ Fin.cast (rfl : m = m))) = known := by
          funext j
          cases known j <;> rfl
        have all := paid rfl
        rw [agree] at all
        exact PacketFormula.allTerms.named (P := P) (known := known) (f := g) all found
      · rw [Function.update_of_ne last] at found
        exact old _ _ found
    · exact old
  | _ => exact old

def slotList (m : ℕ) (ps : List Instruction) : List (Space m) :=
  (ps.filterMap Instruction.writesSlot).filterMap (named m ps)

theorem named_mem {ps : List Instruction} {j : ℕ} (read : named m ps j = some α) :
    α ∈ slotList m ps := by
  refine List.mem_filterMap.mpr ⟨j, ?_, read⟩
  by_contra absent
  have stay (table : ℕ → Option (Space m)) (xs : List Instruction)
      (no : j ∉ xs.filterMap Instruction.writesSlot) :
      xs.foldl remember table j = table j := by
    induction xs generalizing table with
    | nil => rfl
    | cons x xs ih =>
      have diff : x.writesSlot ≠ some j := fun eq =>
        no (List.mem_filterMap.mpr ⟨x, List.mem_cons_self, eq⟩)
      have later : j ∉ xs.filterMap Instruction.writesSlot := by
        intro h
        obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp h
        exact no (List.mem_filterMap.mpr ⟨i, List.mem_cons_of_mem _ hi, eq⟩)
      rw [List.foldl_cons, ih _ later]
      cases x with
      | @absorb d n M k g =>
        rw [remember]
        split
        · exact Function.update_of_ne (fun h => diff (congrArg some h.symm)) _ _
        · rfl
      | _ => rfl
  rw [named, stay _ _ absent] at read
  contradiction

#print axioms reads.remembered
#print axioms named_mem

end Factors
end Hilbert16.CleanRoom
