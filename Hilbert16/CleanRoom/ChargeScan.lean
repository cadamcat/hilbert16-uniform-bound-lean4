import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Charging an actual inverted expression

The charge at a store sees all preceding instructions, including
earlier stores of the very same block. It uses the exposed exponent
of a whole product before deciding whether to charge a divisor.
Source: `05-elimination.tex:264–269,283–314,452–462,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k : ℕ} {a : Space m} {F : FlagSignature m k}

theorem scan_append (F : FlagSignature m k) (start xs ys : List Instruction) :
    scan F start (xs ++ ys) = scan F start xs ++ scan F (start ++ xs) ys := by
  induction xs generalizing start with
  | nil => simp [scan]
  | cons x xs ih => simp only [List.cons_append, scan, ih, List.append_assoc, List.nil_append]

theorem scan_inventory (start : List Instruction) (steps : List (Change m k))
    (h : a ∈ scan F start (steps.flatMap Change.instructions)) : a ∈ inventory F start steps := by
  induction steps generalizing start with
  | nil => exact h
  | cons c cs ih =>
    rw [List.flatMap_cons, scan_append] at h
    rw [inventory, change]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ (ih _ h)

theorem charge_at (start steps : List Instruction) (i : ℕ) {c : Instruction}
    (le : start.length ≤ i) (get : (start ++ steps)[i]? = some c)
    (charged : a ∈ charge F ((start ++ steps).take i) c) : a ∈ scan F start steps := by
  rw [List.getElem?_append_right le] at get
  let j := i - start.length
  have before : (start ++ steps).take i = start ++ steps.take j := by
    rw [List.take_append, List.take_of_length_le le]
  rw [before] at charged
  have split : steps = steps.take j ++ c :: steps.drop (j + 1) := by
    conv => lhs; rw [← List.take_append_drop j steps]
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
    rw [List.drop_eq_getElem_cons lt, eq]
  rw [split, scan_append, scan]
  exact List.mem_append_right _ (List.mem_append_left _ charged)

theorem inverted_charge {d l M K : ℕ} (same : M = m) (ps : List Instruction)
    (f : PacketFormula d l M K) (γ : Space M)
    (seen : γ ∈ (f.exposed ps).exponents) (neg : exponentOfCoordinates M γ < 0) :
    0 < exponentOfCoordinates m (-(γ ∘ Fin.cast same.symm)) ∧
    -(γ ∘ Fin.cast same.symm) ∈ charge F ps (.absorb f) := by
  subst M
  refine ⟨?_, ?_⟩
  · rw [negate_order]
    exact neg_pos.mpr neg
  · rw [charge, dite_eq_left rfl]
    refine List.mem_flatMap.mpr ⟨γ, seen, ?_⟩
    change -γ ∈ costs F γ
    rw [costs, ite_eq_left neg]
    exact List.mem_cons_self

#print axioms scan_inventory
#print axioms charge_at
#print axioms inverted_charge

end Hilbert16.CleanRoom.Factors
