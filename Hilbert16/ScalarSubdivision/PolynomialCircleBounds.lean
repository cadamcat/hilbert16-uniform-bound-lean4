import Mathlib.Analysis.Complex.Liouville
import Hilbert16.ScalarSubdivision.RationalJetNonvanishing
/-! # Polynomial coefficient bounds from a complex circle -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem polynomial_eval_jet_zero (P : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => P.eval z) 0 = (k.factorial : ℂ) * P.coeff k := by
  rw [iteratedDeriv_eval]
  change (Polynomial.derivative^[k] P).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]

/-- A bound on a circle controls every weighted coefficient, with no
restriction on its index or on the degree of the polynomial.
Source: 09-subdivision.tex:414–419,470–477. -/
theorem polynomial_coeff_circle_bound (P : Polynomial ℂ) {r M : ℝ} (hr : 0 < r)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖P.eval z‖ ≤ M) (k : ℕ) :
    ‖P.coeff k‖ * r ^ k ≤ M := by
  have hdiff : Differentiable ℂ (fun z => P.eval z) :=
    (contDiff_eval P 1).differentiable (by norm_num)
  have hjet := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k hr hdiff.diffContOnCl hbound
  rw [polynomial_eval_jet_zero, norm_mul, norm_natCast] at hjet
  have hfactorial : (0 : ℝ) < k.factorial := by positivity
  have h := (le_div_iff₀ (pow_pos hr k)).mp hjet
  nlinarith

#print axioms polynomial_eval_jet_zero
#print axioms polynomial_coeff_circle_bound

end Hilbert16.ScalarSubdivision
