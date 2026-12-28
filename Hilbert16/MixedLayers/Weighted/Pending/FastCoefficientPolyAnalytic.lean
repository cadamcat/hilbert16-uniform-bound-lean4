import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem analyticOnNhd_coeff_finiteFastPolynomial_degreeBound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (D : ℕ)
    (c : (Fin n → ℕ) → E → ℂ)
    (hc : ∀ ν, additiveFastDegree ν ≤ D → AnalyticOnNhd ℂ (c ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial D (fun ν => c ν x)).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (D + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ D),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    have hνmem := Finset.mem_filter.mp hν
    have hdegree : additiveFastDegree (fun i => (ν i).val) ≤ D := by
      simpa [additiveFastDegree] using hνmem.2
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val) hdegree
    · simpa [h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_mul_family {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ m, AnalyticOnNhd ℂ (fun x => (P x).coeff m) U)
    (hQ : ∀ m, AnalyticOnNhd ℂ (fun x => (Q x).coeff m) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem analyticOnNhd_coeff_pow_family {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ m, AnalyticOnNhd ℂ (fun x => (P x).coeff m) U) :
    ∀ j m, AnalyticOnNhd ℂ (fun x => (P x ^ j).coeff m) U := by
  intro j
  induction j with
  | zero =>
      intro m
      simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff m)) U)
  | succ j ih =>
      intro m
      simpa [pow_succ] using analyticOnNhd_coeff_mul_family
        (fun x => P x ^ j) P (fun m => ih m) hP m

/-- A coefficient of a product of powers of truncated fast polynomials whose coefficients depend analytically on a
parameter, at the indices kept by the truncation, depends analytically on the parameter.
Source: `08-mixed.tex:1094–1118`. -/
theorem analyticOnNhd_finiteFastPolynomial_pow_mul_coeff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (D j k : ℕ) (F G : (Fin n → ℕ) → E → ℂ)
    (hF : ∀ ν, additiveFastDegree ν ≤ D → AnalyticOnNhd ℂ (F ν) U)
    (hG : ∀ ν, additiveFastDegree ν ≤ D → AnalyticOnNhd ℂ (G ν) U) (e : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun p => (finiteFastPolynomial D (fun ν => F ν p) ^ j *
      finiteFastPolynomial D (fun ν => G ν p) ^ k).coeff e) U := by
  have hFcoeff : ∀ m, AnalyticOnNhd ℂ
      (fun p => (finiteFastPolynomial D (fun ν => F ν p)).coeff m) U := by
    intro m
    exact analyticOnNhd_coeff_finiteFastPolynomial_degreeBound D F hF m
  have hGcoeff : ∀ m, AnalyticOnNhd ℂ
      (fun p => (finiteFastPolynomial D (fun ν => G ν p)).coeff m) U := by
    intro m
    exact analyticOnNhd_coeff_finiteFastPolynomial_degreeBound D G hG m
  exact analyticOnNhd_coeff_mul_family
    (fun p => finiteFastPolynomial D (fun ν => F ν p) ^ j)
    (fun p => finiteFastPolynomial D (fun ν => G ν p) ^ k)
    (analyticOnNhd_coeff_pow_family _ hFcoeff j)
    (analyticOnNhd_coeff_pow_family _ hGcoeff k) e

end Hilbert16.MixedLayers
