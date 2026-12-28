import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Circle integrals not enclosing the pole
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Metric

/- Proof sketch. On `closedBall c ρ` we have `z + v ≠ 0` (`‖z - c‖ ≤ ρ < ‖c + v‖` and
`z + v = (z - c) + (c + v)`), so the integrand is differentiable on the closed ball;
apply `circleIntegral_eq_zero_of_differentiable_on_off_countable` with the empty set. -/
/-- Circle integral of `exp (z L) / (z + v) ^ k` around a circle not enclosing `-v`. -/
theorem circleIntegral_exp_mul_inv_pow_outside (L c v : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)
    (hout : ρ < ‖c + v‖) :
    (∮ z in C(c, ρ), Complex.exp (z * L) * ((z + v) ^ k)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c ρ, z + v ≠ 0 := by
    intro z hz hzero
    have hzdist : dist z c ≤ ρ := Metric.mem_closedBall.mp hz
    have hv : v = -z := by linear_combination hzero
    have heq : c + v = c - z := by rw [hv]; ring
    have hbound : ‖c + v‖ ≤ ρ := by
      calc
        ‖c + v‖ = ‖z - c‖ := by rw [heq]; exact norm_sub_rev _ _
        _ = dist z c := (dist_eq_norm z c).symm
        _ ≤ ρ := hzdist
    exact (not_lt_of_ge hbound) hout
  let f : ℂ → ℂ := fun z => Complex.exp (z * L) * ((z + v) ^ k)⁻¹
  have hdiff : DifferentiableOn ℂ f (closedBall c ρ) := by
    intro z hz
    have hnum : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w * L)) z := by
      fun_prop
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (w + v) ^ k) z := by
      fun_prop
    have hden : DifferentiableAt ℂ (fun w : ℂ => ((w + v) ^ k)⁻¹) z :=
      hpow.inv (pow_ne_zero k (hne z hz))
    change DifferentiableWithinAt ℂ
      ((fun w : ℂ => Complex.exp (w * L)) * (fun w : ℂ => ((w + v) ^ k)⁻¹))
      (closedBall c ρ) z
    exact (hnum.mul hden).differentiableWithinAt
  apply circleIntegral_eq_zero_of_differentiable_on_off_countable hρ Set.countable_empty
    hdiff.continuousOn
  intro z hz
  have hnum : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w * L)) z := by
    fun_prop
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (w + v) ^ k) z := by
    fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ => ((w + v) ^ k)⁻¹) z :=
    hpow.inv (pow_ne_zero k (hne z (ball_subset_closedBall hz.1)))
  change DifferentiableAt ℂ
    ((fun w : ℂ => Complex.exp (w * L)) * (fun w : ℂ => ((w + v) ^ k)⁻¹)) z
  exact hnum.mul hden

end Hilbert16.MixedLayers
