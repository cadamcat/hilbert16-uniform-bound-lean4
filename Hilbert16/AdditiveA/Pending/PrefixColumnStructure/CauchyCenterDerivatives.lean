import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.Blueprint.Controls
/-! # Cauchy estimates for all derivative orders at a ball centre -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Allocate `δ := R/(N+1)` to each derivative order. For `r ≤ N`,
`r*δ < R`, so the centre belongs to the smaller Cauchy ball.
Apply `real_iteratedFDeriv_bound_of_analytic_ball` and rewrite
`2/δ = 2*(N+1)/R`. Source: `04-calculus.tex:280–313`. -/
theorem real_iteratedFDeriv_center_bound {d : ℕ} (N : ℕ)
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hf : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M) :
    ∀ r : ℕ, r ≤ N →
      ‖iteratedFDeriv ℝ r f x‖ ≤ M * (2 * ((N : ℝ) + 1) / R) ^ r := by
  intro r hrN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hδ : 0 < R / ((N : ℝ) + 1) := div_pos hR hN1
  have hrN' : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
  -- `r ≤ N` gives `r < N + 1`, so the centre survives after `r` shares of the radius.
  have hrδ : (r : ℝ) * (R / ((N : ℝ) + 1)) < R := by
    rw [mul_div_assoc', div_lt_iff₀ hN1]
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hrN')]
  have hx : x ∈ Metric.ball x (R - (r : ℝ) * (R / ((N : ℝ) + 1))) := by
    rw [Metric.mem_ball, dist_self]
    linarith
  have hder := real_iteratedFDeriv_bound_of_analytic_ball
    (δ := R / ((N : ℝ) + 1)) hM hδ hf hbound r hx
  have htwo : 2 / (R / ((N : ℝ) + 1)) = 2 * ((N : ℝ) + 1) / R := by
    rw [div_div_eq_mul_div]
  rw [htwo] at hder
  exact hder

end Hilbert16.AdditiveA
