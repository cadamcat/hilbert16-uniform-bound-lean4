import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.RationalJetNonvanishing
/-! # Top jets of monic polynomials with a linear drift -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem monic_polynomial_top_jet {m : ℕ} {P : Polynomial ℂ}
    (hdegree : P.natDegree ≤ m) (htop : P.coeff m = 1) (z : ℂ) :
    iteratedDeriv m (fun w => P.eval w) z = (m.factorial : ℂ) := by
  have hpoly : Polynomial.derivative^[m] P = Polynomial.C (m.factorial : ℂ) := by
    ext k
    rw [Polynomial.coeff_iterate_derivative]
    by_cases hk : k = 0
    · subst k
      simp only [zero_add, htop, Nat.descFactorial_self, nsmul_eq_mul, mul_one,
        Polynomial.coeff_C_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.trans_lt (by omega)),
        smul_zero, Polynomial.coeff_C, if_neg hk]
  rw [iteratedDeriv_eval, hpoly]
  simp only [Polynomial.eval_C]

theorem innerMonicPolynomial_top_jet {n : ℕ} (d : Fin (n + 1) → ℝ) (z : ℂ) :
    iteratedDeriv (n + 1) (fun w => (innerMonicPolynomial d).eval w) z =
      ((n + 1).factorial : ℂ) :=
  monic_polynomial_top_jet (innerMonicPolynomial_degree d) (innerMonicPolynomial_top d) z

/-- At order at least two, a linear drift does not change the monic
top jet. Only the actual remainder derivative enters its lower bound.
Source: 09-subdivision.tex:516–520. -/
theorem inner_monic_top_jet_lower {n : ℕ} (hn : 0 < n) (d : Fin (n + 1) → ℝ)
    (E : ℂ → ℂ) (β z : ℂ) (hE : ContDiffAt ℂ (n + 1) E z)
    (hsmall : ‖iteratedDeriv (n + 1) E z‖ ≤ ((n + 1).factorial : ℝ) / 2) :
    ((n + 1).factorial : ℝ) / 2 ≤
      ‖iteratedDeriv (n + 1) (fun w => (innerMonicPolynomial d).eval w + E w - β * w) z‖ := by
  have hlinear : ContDiffAt ℂ (n + 1) (fun w : ℂ => β * w) z :=
    contDiffAt_const.mul contDiffAt_id
  rw [iteratedDeriv_fun_sub (((contDiff_eval _ (n + 1)).contDiffAt).add hE) hlinear,
    iteratedDeriv_fun_add (contDiff_eval _ (n + 1)).contDiffAt hE,
    innerMonicPolynomial_top_jet, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
  simp only [if_neg (show n + 1 ≠ 0 by omega), if_neg (show n + 1 ≠ 1 by omega),
    mul_zero, sub_zero]
  have htriangle := norm_sub_le
    (((n + 1).factorial : ℂ) + iteratedDeriv (n + 1) E z) (iteratedDeriv (n + 1) E z)
  rw [add_sub_cancel_right, norm_natCast] at htriangle
  linarith

#print axioms monic_polynomial_top_jet
#print axioms innerMonicPolynomial_top_jet
#print axioms inner_monic_top_jet_lower

end Hilbert16.ScalarSubdivision
