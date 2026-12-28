import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The finite drift products are analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. (1) For `g` analytic on the open `U`, `x ↦ deriv (fun u => g (x.1, u)) x.2` is
analytic on `U`: it equals `fderiv ℂ g x (0, 1)` (chain rule with `u ↦ (x.1, u)`), and
`fderiv` of an analytic function is analytic on the open set (`AnalyticOnNhd.fderiv`), composed
with the continuous linear evaluation at `(0, 1)`. (2) By `MvPolynomial.coeff_mul` the
coefficient of the product is a finite sum over the antidiagonal of products of coefficients
of the two `finiteFastPolynomial`s, each of which is either `0` or the value at `x` of an
analytic function (`MvPolynomial.coeff_sum`, `coeff_monomial`). Finite sums and products of
analytic functions are analytic. -/
open MvPolynomial in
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

open MvPolynomial in
private theorem analyticOnNhd_coeff_mul_finiteFast {n : ℕ} {E : Type*} [NormedAddCommGroup E]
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
  simpa only [← Finset.sum_fn, coeff_mul] using hsum

private theorem analyticOnNhd_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set (E × ℂ)} (hU : IsOpen U) {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x : E × ℂ => deriv (fun u => f (x.1, u)) x.2) U := by
  have h_fderiv : AnalyticOnNhd ℂ (fderiv ℂ f) U := hf.fderiv_of_isOpen hU
  have h_eval : AnalyticOnNhd ℂ (fun x : E × ℂ => fderiv ℂ f x (0, 1)) U :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).comp_analyticOnNhd h_fderiv
  refine h_eval.congr hU (fun x hx => ?_)
  have hdiff : DifferentiableAt ℂ f x := (hf x hx).differentiableAt
  have hg : HasFDerivAt (fun u : ℂ => (x.1, u)) (ContinuousLinearMap.inr ℂ E ℂ) x.2 :=
    hasFDerivAt_prodMk_right x.1 x.2
  have hcomp : HasFDerivAt (fun u : ℂ => f (x.1, u))
      ((fderiv ℂ f x).comp (ContinuousLinearMap.inr ℂ E ℂ)) x.2 :=
    hdiff.hasFDerivAt.comp x.2 hg
  have hderiv : deriv (fun u : ℂ => f (x.1, u)) x.2 =
      ((fderiv ℂ f x).comp (ContinuousLinearMap.inr ℂ E ℂ)) 1 :=
    hcomp.hasDerivAt.deriv
  rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- The exact finite coefficient of `∂ᵤt · 𝒞` is analytic wherever the coefficients are.
Source: `06-additive.tex:262–267`. -/
theorem analyticOnNhd_additiveBDriftProduct (S : AdditiveBSpec) {U : Set (AdditiveBPoint S)}
    (hU : IsOpen U) (t c : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S)
    (ht : ∀ ν, AnalyticOnNhd ℂ (t ν) U) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) U) :
    AnalyticOnNhd ℂ (additiveBDriftProduct S t c μ) U := by
  let dt : AdditiveResidualCoefficients S := fun ν x => deriv (fun u => t ν (x.1, u)) x.2
  have hdt : ∀ ν, AnalyticOnNhd ℂ (dt ν) U := fun ν => analyticOnNhd_deriv_snd hU (ht ν)
  exact analyticOnNhd_coeff_mul_finiteFast (additiveFastDegree μ) dt c hdt hc (Finsupp.equivFunOnFinite.symm μ)

end Hilbert16.AdditiveB
