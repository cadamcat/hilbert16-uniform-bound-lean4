import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Hilbert16.Retest.SupportAlgebra
/-!
# Positive real words with a bounded sum

A left-finite strict-positive real support has finitely many ordered words
within any real sum budget. This bounds positive first-coordinate patterns
in a successive-prefix support argument. It does not impose a bound on
whole lexicographic initial segments in higher rank.
-/

namespace Hilbert16.Retest

/-- Ordered real seed words whose sum fits a given first-coordinate budget. -/
def realWordsBelow (S : Set ℝ) (M : ℝ) : Set (List ℝ) :=
  {l | (∀ a ∈ l, a ∈ S) ∧ l.sum ≤ M}

/-- Under left finiteness and strict positivity, a real sum budget allows
only finitely many ordered seed words, of any length. -/
theorem finite_realWordsBelow {S : Set ℝ}
    (hS : ∀ M : ℝ, (S ∩ Set.Iic M).Finite)
    (hpos : ∀ a ∈ S, 0 < a) (M : ℝ) : (realWordsBelow S M).Finite := by
  let F := S ∩ Set.Iic M
  have hF : F.Finite := hS M
  have halphabet : ∀ l ∈ realWordsBelow S M, ∀ a ∈ l, a ∈ F := by
    intro l hl a ha
    refine ⟨hl.1 a ha, ?_⟩
    exact (List.single_le_sum (fun b hb => (hpos b (hl.1 b hb)).le) a ha).trans hl.2
  by_cases hnonempty : F.Nonempty
  · let δ := hF.isWF.min hnonempty
    have hδmem : δ ∈ F := hF.isWF.min_mem hnonempty
    have hδpos : 0 < δ := hpos δ hδmem.1
    have hδle : ∀ a ∈ F, δ ≤ a := by
      intro a ha
      exact le_of_not_gt (hF.isWF.not_lt_min hnonempty ha)
    obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
    have : Finite F := hF.to_subtype
    refine ((List.finite_length_le F N).image (List.map (fun a : F => (a : ℝ)))).subset ?_
    intro l hl
    have hletters : ∀ a ∈ l, a ∈ F := halphabet l hl
    have hsum : (l.length : ℝ) * δ ≤ M := by
      have hbound := List.length_nsmul_le_sum l δ (fun a ha => hδle a (hletters a ha))
      have hbound' : (l.length : ℝ) * δ ≤ l.sum := by
        simpa only [nsmul_eq_mul] using hbound
      exact hbound'.trans hl.2
    have hlen : l.length ≤ N :=
      (Nat.cast_le (α := ℝ)).mp (((le_div_iff₀ hδpos).mpr hsum).trans hN.le)
    refine ⟨l.attachWith (fun a => a ∈ F) hletters, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, List.length_attachWith] using hlen
    · exact List.attachWith_map_subtype_val hletters
  · refine (Set.finite_singleton ([] : List ℝ)).subset ?_
    intro l hl
    cases l with
    | nil => rfl
    | cons a l => exact (hnonempty ⟨a, halphabet _ hl a (by simp)⟩).elim

#print axioms finite_realWordsBelow

end Hilbert16.Retest
