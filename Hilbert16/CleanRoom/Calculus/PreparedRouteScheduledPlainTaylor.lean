import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaMapReverse
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.StoreCompare
/-! # Monomial occurrences of ambient Taylor polynomials -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set

variable {d n m k : ℕ} (f : PacketFormula d n m k)

private theorem monomials_pow (j : ℕ) : (f.pow j).Monomials ⊆ f.Monomials := by
  induction j with
  | zero => exact empty_subset _
  | succ j ih => exact union_subset ih (Subset.refl _)

private theorem monomials_iterate (i : Fin n) (j : ℕ) :
    ((PacketFormula.deriv i)^[j] f).Monomials = f.Monomials := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Monomials, ih]

/-- Increasing the depth of a reverse Taylor polynomial does not
introduce another exponent vector.
Source: `05-elimination.tex:264–281,436–461`. -/
theorem reverse_monomials (i : Fin n) (depth : ℕ) :
    (f.reverseTaylor i depth).Monomials ⊆ f.Monomials := by
  induction depth with
  | zero => exact empty_subset _
  | succ j ih =>
    rw [reverseTaylor, Monomials, Monomials, Monomials, monomials_iterate]
    refine union_subset ih (union_subset (union_subset (empty_subset _) ?_) (Subset.refl _))
    exact (monomials_pow _ j).trans (union_subset (empty_subset _) (empty_subset _))

#print axioms reverse_monomials

end Hilbert16.CleanRoom.PacketFormula
