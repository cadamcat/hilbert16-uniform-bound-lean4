import Mathlib.Algebra.MvPolynomial.Basic
/-!
# Two-variable exponents

Exponents of monomials in the slow order and the fiber degree, written as
finitely supported functions on `Fin 2`.
-/

noncomputable section

namespace Hilbert16.OneRateStable

/-- The exponent with slow order `j` and fiber degree `m`. -/
def finTwoIndex (j m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 2 => if i = 0 then j else m)

@[simp] theorem finTwoIndex_zero (j m : ℕ) : finTwoIndex j m 0 = j := by
  simp [finTwoIndex]

@[simp] theorem finTwoIndex_one (j m : ℕ) : finTwoIndex j m 1 = m := by
  simp [finTwoIndex]

theorem finTwoIndex_eta (n : Fin 2 →₀ ℕ) : finTwoIndex (n 0) (n 1) = n := by
  ext i
  fin_cases i <;> simp

theorem finTwoIndex_add (a p b q : ℕ) :
    finTwoIndex a p + finTwoIndex b q = finTwoIndex (a + b) (p + q) := by
  ext i
  fin_cases i <;> simp

theorem finTwoIndex_eq_zero_iff (j m : ℕ) : finTwoIndex j m = 0 ↔ j = 0 ∧ m = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun n => n 0) h, by simpa using congrArg (fun n => n 1) h⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> simp

end Hilbert16.OneRateStable
