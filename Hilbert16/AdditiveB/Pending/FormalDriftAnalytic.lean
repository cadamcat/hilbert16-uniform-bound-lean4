import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal drift product of analytic data is analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem analyticOnNhd_coeff_formalSlowPolynomial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (c : ℕ → E → ℂ) (j k : ℕ)
    (hc : ∀ i, AnalyticOnNhd ℂ (c i) U) :
    AnalyticOnNhd ℂ
      (fun x => (formalSlowPolynomial (fun i => c i x) j).coeff k) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ i ∈ Finset.range (j + 1), fun x : E => if k = i then c i x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro i hi
    by_cases hik : k = i
    · simpa [hik] using hc i
    · simpa [hik] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [formalSlowPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_ringFastPolynomial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {n : ℕ}
    (N : ℕ) (P : (Fin n → ℕ) → E → Polynomial ℂ)
    (hP : ∀ ν k, AnalyticOnNhd ℂ (fun x => (P ν x).coeff k) U)
    (m : Fin n →₀ ℕ) (k : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => ((ringFastPolynomial N (fun ν => P ν x)).coeff m).coeff k) U := by
  classical
  let indices := (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
    (fun μ => (∑ i, (μ i).val) ≤ N)
  have hsum : AnalyticOnNhd ℂ
      (∑ μ ∈ indices, fun x : E =>
        (if Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m then
          P (fun i => (μ i).val) x else 0).coeff k) U := by
    apply Finset.analyticOnNhd_sum
    intro μ hμ
    by_cases hm : Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
    · simpa [hm] using hP (fun i => (μ i).val) k
    · simpa [hm] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [ringFastPolynomial, indices, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_polynomial_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P Q : E → Polynomial ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) U)
    (k : ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff k) U := by
  have hsum : AnalyticOnNhd ℂ
      (∑ pq ∈ Finset.antidiagonal k, fun x : E =>
        (P x).coeff pq.1 * (Q x).coeff pq.2) U := by
    apply Finset.analyticOnNhd_sum
    intro pq hpq
    exact (hP pq.1).mul (hQ pq.2)
  simpa only [Polynomial.coeff_mul, ← Finset.sum_fn] using hsum

set_option maxHeartbeats 800000 in
private theorem analyticOnNhd_coeff_ringConvolutionCoefficient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {n : ℕ}
    (N : ℕ) (a b : (Fin n → ℕ) → E → Polynomial ℂ)
    (ha : ∀ ν k, AnalyticOnNhd ℂ (fun x => (a ν x).coeff k) U)
    (hb : ∀ ν k, AnalyticOnNhd ℂ (fun x => (b ν x).coeff k) U)
    (μ : Fin n → ℕ) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => ((ringFastPolynomial N (fun ν => a ν x) *
        ringFastPolynomial N (fun ν => b ν x)).coeff
          (Finsupp.equivFunOnFinite.symm μ)).coeff j) U := by
  classical
  let A : E → MvPolynomial (Fin n) (Polynomial ℂ) := fun x =>
    ringFastPolynomial N (fun ν => a ν x)
  let B : E → MvPolynomial (Fin n) (Polynomial ℂ) := fun x =>
    ringFastPolynomial N (fun ν => b ν x)
  have hA : ∀ p k, AnalyticOnNhd ℂ (fun x => ((A x).coeff p).coeff k) U := by
    intro p k
    exact analyticOnNhd_coeff_ringFastPolynomial N a ha p k
  have hB : ∀ p k, AnalyticOnNhd ℂ (fun x => ((B x).coeff p).coeff k) U := by
    intro p k
    exact analyticOnNhd_coeff_ringFastPolynomial N b hb p k
  let m := Finsupp.equivFunOnFinite.symm μ
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.antidiagonal m, fun x : E =>
        (((A x).coeff p.1) * ((B x).coeff p.2)).coeff j) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact analyticOnNhd_coeff_polynomial_mul
      (fun x => (A x).coeff p.1) (fun x => (B x).coeff p.2)
      (hA p.1) (hB p.2) j
  have hsum' : AnalyticOnNhd ℂ
      (fun x => ∑ p ∈ Finset.antidiagonal m,
        (((A x).coeff p.1) * ((B x).coeff p.2)).coeff j) U := by
    simpa only [← Finset.sum_fn] using hsum
  have hcoeff (x : E) : ((A x * B x).coeff m).coeff j =
      ∑ p ∈ Finset.antidiagonal m,
        (((A x).coeff p.1) * ((B x).coeff p.2)).coeff j := by
    simp only [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
  have hfun : (fun x : E => ((A x * B x).coeff m).coeff j) =
      (fun x => ∑ p ∈ Finset.antidiagonal m,
        (((A x).coeff p.1) * ((B x).coeff p.2)).coeff j) := by
    funext x
    exact hcoeff x
  change AnalyticOnNhd ℂ (fun x => ((A x * B x).coeff m).coeff j) U
  rw [hfun]
  exact hsum'

/- Proof sketch. `residualFormalDrift S c μ j x` is the `h^j` coefficient of the `μ` coefficient
of a product of two finite polynomials: `MvPolynomial.coeff_mul` gives a finite sum over
`ν + ν' = μ` of products, and `Polynomial.coeff_mul` a finite sum over `i + i' = j` of
`formalStateDeriv S (c true ν i) x * c false ν' i' x` (after `formalSlowPolynomial` is expanded).
`Finset.analyticOnNhd_sum` and `AnalyticOnNhd.mul` conclude. -/
/-- The `h^j` coefficient of the formal drift product is analytic wherever the state derivatives
of the formal transformation coefficients and the formal drift are.
Source: `06-additive.tex:262–265,475–493`. -/
theorem analyticOnNhd_residualFormalDrift (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} (c : AdditiveBFormalArray S) (μ : AdditiveFastIndex S)
    (j : ℕ) (hd : ∀ ν i, AnalyticOnNhd ℂ (formalStateDeriv S (c true ν i)) U)
    (hc : ∀ ν i, AnalyticOnNhd ℂ (c false ν i) U) :
    AnalyticOnNhd ℂ (residualFormalDrift S c μ j) U := by
  change AnalyticOnNhd ℂ
    (fun x => ((ringFastPolynomial (additiveFastDegree μ)
      (fun ν => formalSlowPolynomial (fun i => formalStateDeriv S (c true ν i) x) j) *
      ringFastPolynomial (additiveFastDegree μ)
      (fun ν => formalSlowPolynomial (fun i => c false ν i x) j)).coeff
        (Finsupp.equivFunOnFinite.symm μ)).coeff j) U
  exact analyticOnNhd_coeff_ringConvolutionCoefficient (additiveFastDegree μ)
    (fun ν x => formalSlowPolynomial (fun i => formalStateDeriv S (c true ν i) x) j)
    (fun ν x => formalSlowPolynomial (fun i => c false ν i x) j)
    (by
      intro ν k
      exact analyticOnNhd_coeff_formalSlowPolynomial
        (fun i x => formalStateDeriv S (c true ν i) x) j k (hd ν))
    (by
      intro ν k
      exact analyticOnNhd_coeff_formalSlowPolynomial
        (fun i x => c false ν i x) j k (hc ν))
    μ j

end Hilbert16.AdditiveB
