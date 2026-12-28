import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedSourceCount
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
/-! # Each original requested expansion fits the common finite count -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Each entry of a list of natural numbers is at most the list sum. -/
private theorem nat_mem_le_list_sum {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.sum_cons]
    cases ha with
    | head => exact Nat.le_add_right _ _
    | tail _ ha => exact le_trans (ih ha) (Nat.le_add_left xs.sum x)

/-- The requested occurrence contributes one key, and the word is one
entry of Q.derivatives. Both nonnegative summands are bounded by the defining
sum. The nonterminal condition is band.isLt, and proof irrelevance identifies
the original dependent label and prefix. No subset of labels is sampled.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
theorem displayedSourceExpansion_length_le {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (Q : PacketRequest m n k b) (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (hlabel : Q.RequestedMainLabel sign ⟨band.castSucc, alpha⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ Q.derivatives) :
    (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word).length ≤
      displayedSourceExpansionCount C gamma Q := by
  unfold displayedSourceExpansionCount
  let label : Bool × PacketLabel m := (sign, ⟨band.castSucc, alpha⟩)
  have hlabelList : label ∈ displayedFactorKeys Q.labels Q.domainUses := mem_displayedFactorKeys hlabel
  have hwordList : word ∈ Q.derivatives.toList := Finset.mem_toList.mpr hword
  let lengths : List ℕ :=
    Q.derivatives.toList.map fun w =>
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) w).length
  have hlenMem :
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word).length ∈
        lengths :=
    List.mem_map_of_mem hwordList
  have hsummand :
      (if h : label.2.1.val < m then
        (Q.derivatives.toList.map fun word =>
          (formulaSourceExpansion
            (sourceDisplayedFormula C gamma label.1 ⟨label.2.1.val, h⟩ label.2.2) word).length).sum
      else 0) = lengths.sum := by
    rw [dite_eq_left (show label.2.1.val < m from band.isLt)]
    rfl
  exact le_trans (nat_mem_le_list_sum hlenMem)
    (nat_mem_le_list_sum (List.mem_map.mpr ⟨label, hlabelList, hsummand⟩))

end Hilbert16.ExponentialMonomial
