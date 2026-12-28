import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.Retest.PrefixSupport
/-! # Splitting a strict monomial into two equal factors

Reserve one factor for the logarithmic derivatives of a moderate
monomial and the other to certify strictly positive order.
Source: `05-elimination.tex:120–131,156–173,264–281,295–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m : ℕ}

def halfExponent (ν : Space m) : Space m := fun j => ν j / 2

theorem halfExponent_order (ν : Space m) :
    exponentOfCoordinates m (halfExponent ν) + exponentOfCoordinates m (halfExponent ν) =
      exponentOfCoordinates m ν := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (ν 0 / 2 + ν 0 / 2, exponentOfCoordinates m (halfExponent (Fin.tail ν)) +
      exponentOfCoordinates m (halfExponent (Fin.tail ν))) =
      toLex (ν 0, exponentOfCoordinates m (Fin.tail ν))
    rw [ih, add_halves]

theorem halfExponent_pos {ν : Space m} (strict : 0 < exponentOfCoordinates m ν) :
    0 < exponentOfCoordinates m (halfExponent ν) := by
  by_contra! h
  exact strict.not_ge ((halfExponent_order ν).symm.le.trans (add_nonpos h h))

namespace Factors

theorem exponential_half (ν x : Space m) :
    exponential (halfExponent ν) x ^ 2 = exponential ν x := by
  rw [sq, exponential, ← Real.exp_add, ← neg_add, ← Finset.sum_add_distrib]
  simp only [halfExponent, ← add_mul, add_halves, exponential]

theorem moderate.half {ν γ : Space m} {u : ℕ → Space m}
    (test : moderate γ u (exponential ν ∘ u)) :
    moderate γ u (exponential (halfExponent ν) ∘ u) := by
  obtain ⟨N, both⟩ := test
  refine ⟨2 * N, ?_⟩
  filter_upwards [both] with i hi
  rw [Function.comp_apply, pow_mul, exponential_half]
  exact hi

#print axioms halfExponent_pos
#print axioms exponential_half
#print axioms moderate.half

end Factors
end Hilbert16.CleanRoom
