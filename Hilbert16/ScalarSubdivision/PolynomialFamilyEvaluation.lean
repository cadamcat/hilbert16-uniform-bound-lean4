import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.RationalScalarData
/-! # Definable and continuous evaluation of finite polynomial families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem DefinablePolynomialFamily.derivative {n : ℕ} {U : Set (Space n)}
    {N : Space n → Polynomial ℝ} (hN : DefinablePolynomialFamily U N) :
    DefinablePolynomialFamily U (fun x => (N x).derivative) := by
  intro k
  have hc : GloballySubanalyticOn U (fun _ => (k + 1 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn
      (globallySubanalyticOn_domain (hN (k + 1))) (MvPolynomial.C (k + 1 : ℝ))
  simpa only [Polynomial.coeff_derivative] using globallySubanalyticOn_mul (hN (k + 1)) hc

theorem DefinablePolynomialFamily.eval_at {n m : ℕ} {U : Set (Space n)}
    {N : Space n → Polynomial ℝ} (hN : DefinablePolynomialFamily U N)
    (hdegree : ∀ x, (N x).natDegree ≤ m) {z : Space n → ℝ}
    (hz : GloballySubanalyticOn U z) :
    GloballySubanalyticOn U (fun x => (N x).eval (z x)) := by
  have hs := globallySubanalyticOn_finset_sum (globallySubanalyticOn_domain hz) Finset.univ
    (fun k : Fin (m + 1) => fun x => (N x).coeff k.val * z x ^ k.val)
    (fun k _ => globallySubanalyticOn_mul (hN k.val) (globallySubanalyticOn_pow hz k.val))
  have heq : (fun x => (N x).eval (z x)) =
      (fun x => ∑ k : Fin (m + 1), (N x).coeff k.val * z x ^ k.val) :=
    funext (fun x => RationalScalarData.eval_eq_sum_coeff _ (hdegree x) _)
  rwa [← heq] at hs

theorem polynomialFamily_eval_continuousOn {T : Type*} [TopologicalSpace T]
    {U : Set T} {N : T → Polynomial ℝ} {z : T → ℝ} {m : ℕ}
    (hdegree : ∀ x, (N x).natDegree ≤ m)
    (hcoeff : ∀ k : ℕ, ContinuousOn (fun x => (N x).coeff k) U)
    (hz : ContinuousOn z U) : ContinuousOn (fun x => (N x).eval (z x)) U := by
  have hs : ContinuousOn
      (fun x => ∑ k : Fin (m + 1), (N x).coeff k.val * z x ^ k.val) U :=
    continuousOn_finsetSum _ (fun k _ => (hcoeff k.val).mul (hz.pow k.val))
  have heq : (fun x => (N x).eval (z x)) =
      (fun x => ∑ k : Fin (m + 1), (N x).coeff k.val * z x ^ k.val) :=
    funext (fun x => RationalScalarData.eval_eq_sum_coeff _ (hdegree x) _)
  rwa [← heq] at hs

theorem polynomialFamily_derivative_coeff_continuousOn {T : Type*} [TopologicalSpace T]
    {U : Set T} {N : T → Polynomial ℝ}
    (hcoeff : ∀ k : ℕ, ContinuousOn (fun x => (N x).coeff k) U) (k : ℕ) :
    ContinuousOn (fun x => (N x).derivative.coeff k) U := by
  simp only [Polynomial.coeff_derivative]
  intro x hx
  exact (hcoeff (k + 1) x hx).mul_const (k + 1 : ℝ)

theorem deriv_polynomial_quotient (N D : Polynomial ℝ) {z : ℝ} (hD : D.eval z ≠ 0) :
    deriv (fun t : ℝ => N.eval t / D.eval t) z =
      (N.derivative.eval z * D.eval z - N.eval z * D.derivative.eval z) / D.eval z ^ 2 :=
  ((N.hasDerivAt z).div (D.hasDerivAt z) hD).deriv

#print axioms DefinablePolynomialFamily.eval_at
#print axioms polynomialFamily_eval_continuousOn
#print axioms deriv_polynomial_quotient

end Hilbert16.ScalarSubdivision
