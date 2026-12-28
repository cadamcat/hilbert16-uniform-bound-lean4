import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Hilbert16.Blueprint.Controls
/-!
# Lower bound for finitely many nonzero rationals
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-
Proof sketch:
If `Q.filter (· ≠ 0)` is empty take `q = 1`. Otherwise take
`q = (Q.filter (· ≠ 0)).inf' _ (fun x => |(x : ℝ)|)`, positive since each
element is nonzero (`Finset.lt_inf'_iff`), and `Finset.inf'_le` gives the bound.
-/
/-- A finite set of nonzero rationals has a positive lower bound on absolute values. -/
theorem exists_rate_lower (Q : Finset ℚ) : ∃ q : ℝ, 0 < q ∧ ∀ x ∈ Q, x ≠ 0 → q ≤ |(x : ℝ)| :=
  by
    classical
    let S := Q.filter fun x => x ≠ 0
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS fun x => |(x : ℝ)|, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro x hx
        rw [abs_pos]
        exact_mod_cast (Finset.mem_filter.mp hx).2
      · intro x hx hx0
        exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hx, hx0⟩)
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx hx0
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hx0⟩
      exact (hS ⟨x, hxS⟩).elim

end Hilbert16.BoxKernels
