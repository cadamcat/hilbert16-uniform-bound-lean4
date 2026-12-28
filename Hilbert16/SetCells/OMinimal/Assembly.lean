import Hilbert16.Preparation.SetCellConsequences
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Basic
import Hilbert16.SetCells.OMinimal.FunctionStep
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Analytic cell decomposition by induction on the dimension

The zero-dimensional space is one point, so it is one cell on which every
function is analytic. Each step raises the dimension by one, given
o-minimality of the line, generic analyticity, and the uniform bound for
finite fibers in the next dimension, which in turn may use refinement in
all lower dimensions.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- Refinement in dimension zero. -/
theorem refinementAt_zero : RefinementAt 0 := by
  intro M N S f _ _
  refine ⟨trivialAnalyticPartition 0, ?_, ?_⟩
  · intro c i
    by_cases h : (S i).Nonempty
    · left
      obtain ⟨x, hx⟩ := h
      intro y _
      have : y = x := Subsingleton.elim y x
      rw [this]
      exact hx
    · right
      rw [not_nonempty_iff_eq_empty] at h
      rw [h]
      exact disjoint_empty _
  · intro c j
    have hconst : f j = fun _ => f j 0 := by
      funext x
      rw [Subsingleton.elim x 0]
    rw [hconst]
    exact analyticOn_const

/-- Refinement in every dimension, from the analytic inputs and the
finiteness lemma. -/
theorem refinementAt_all (hO : OMinimalLine) (hΩ : GenericAnalyticity)
    (hFL : ∀ n, (∀ d, d ≤ n → RefinementAt d) → FiniteFiberBound n) :
    ∀ n, RefinementAt n := by
  have h : ∀ n, ∀ d, d ≤ n → RefinementAt d := by
    intro n
    induction n with
    | zero =>
        intro d hd
        rw [Nat.le_zero.mp hd]
        exact refinementAt_zero
    | succ n ih =>
        intro d hd
        rcases Nat.lt_or_eq_of_le hd with hlt | heq
        · exact ih d (by omega)
        · rw [heq]
          exact refinementAt_succ hO hΩ (ih n le_rfl) (hFL n ih)
  exact fun n => h n n le_rfl

/-- Compatible analytic cell decomposition of definable sets, from the
analytic inputs and the finiteness lemma. -/
theorem compatibleAnalyticCellDecomposition_of_finiteness (hO : OMinimalLine)
    (hΩ : GenericAnalyticity)
    (hFL : ∀ n, (∀ d, d ≤ n → RefinementAt d) → FiniteFiberBound n) :
    CompatibleAnalyticCellDecomposition := by
  intro n M S hS
  obtain ⟨D, hD, _⟩ := refinementAt_all hO hΩ hFL n M 0 S (fun j => Fin.elim0 j) hS
    (fun j => Fin.elim0 j)
  exact ⟨D, hD⟩

end Hilbert16.SetCells.OMinimal
