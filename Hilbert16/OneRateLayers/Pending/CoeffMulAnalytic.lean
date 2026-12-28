import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Analytic dependence of products of finite fast polynomials
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open MvPolynomial Hilbert16.Blueprint.Elimination

private theorem analyticOnNhd_coeff_finiteFastPolynomial {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
          then c (fun i => (μ i).val) x else 0) V := by
    apply Finset.analyticOnNhd_sum
    intro μ hμ
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
    · simpa [h] using hc (fun i => (μ i).val)
    · simpa [h] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
  simpa only [finiteFastPolynomial, coeff_sum, coeff_monomial, ← Finset.sum_fn] using hsum

/- Proof sketch. `coeff_mul` writes the coefficient as a finite sum over the
antidiagonal of products of coefficients; each coefficient of a finite fast
polynomial is `c ν x` or `0` (expand `finiteFastPolynomial` with `coeff_sum` and
`coeff_monomial`, a finite sum of analytic functions). Use
`AnalyticOnNhd.mul`, `Finset.analyticOnNhd_sum`. -/
/-- Every coefficient of the product of two finite fast polynomials with
analytic coefficients is analytic. -/
theorem analyticOnNhd_coeff_mul_finiteFast {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Set E} (N : ℕ) (a b : (Fin n → ℕ) → E → ℂ)
    (ha : ∀ ν, AnalyticOnNhd ℂ (a ν) V) (hb : ∀ ν, AnalyticOnNhd ℂ (b ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => a ν x) *
      finiteFastPolynomial N (fun ν => b ν x)).coeff m) V := by
  classical
  have ha' : ∀ k : Fin n →₀ ℕ,
      AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial N (fun ν => a ν) (fun ν => ha ν) k
  have hb' : ∀ k : Fin n →₀ ℕ,
      AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => b ν x)).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial N (fun ν => b ν) (fun ν => hb ν) k
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.antidiagonal m,
        fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff p.1 *
          (finiteFastPolynomial N (fun ν => b ν x)).coeff p.2) V := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (ha' p.1).mul (hb' p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

end Hilbert16.OneRateLayers
