import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.ScalarSubdivision.FarLeadingFactors
/-! # Exact normalized numerator factors on prepared far charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem polynomial_eval_leading_factorization_w {N : ℕ} (Q : Polynomial ℝ)
    (hQ : Q.natDegree ≤ N) (r : Fin (N + 1)) {u : ℝ}
    (hu : u ≠ 0) (hr : Q.coeff r.val ≠ 0) :
    Q.eval u = Q.coeff r.val * u ^ r.val *
      (1 + numeratorCorrection (fun l : Fin (N + 1) => Q.coeff l.val) r u) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  rw [← Fin.sum_univ_eq_sum_range (fun l => Q.coeff l * u ^ l)]
  exact
    numerator_leading_factorization (fun l : Fin (N + 1) => Q.coeff l.val) r hu hr

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

end Hilbert16.ScalarSubdivision
