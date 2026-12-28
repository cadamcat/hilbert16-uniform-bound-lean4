import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.Blueprint.Controls
/-! # Positive real derivatives of the real part on analytic balls -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Apply `real_iteratedFDeriv_bound_of_analytic_ball` to
`y -> f y - f x`, with `delta := R / (N + 1)`. For `r <= N` the
center lies in the required shrinking ball. Positive derivatives
ignore the subtracted constant. Postcompose the derivative with
`Complex.reCLM`, whose operator norm is at most one, and simplify
`2 / delta = 2 * (N + 1) / R`.
Source: `04-calculus.tex:90–109,280–313`; `06-additive.tex:1436–1450`. -/
theorem realPart_iteratedFDeriv_bound_of_analytic_ball {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y - f x‖ ≤ M)
    (N r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) :
    ‖iteratedFDeriv ℝ r (fun y => (f y).re) x‖ ≤
      M * (2 * ((N : ℝ) + 1) / R) ^ r := by
  have hr0 : r ≠ 0 := by omega
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hδ : 0 < R / ((N : ℝ) + 1) := div_pos hR hN1
  have hrN' : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
  have hrδ : (r : ℝ) * (R / ((N : ℝ) + 1)) < R := by
    rw [mul_div_assoc', div_lt_iff₀ hN1]
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hrN')]
  have hx : x ∈ Metric.ball x R := Metric.mem_ball_self hR
  have hxr : x ∈ Metric.ball x (R - (r : ℝ) * (R / ((N : ℝ) + 1))) := by
    rw [Metric.mem_ball, dist_self]
    linarith
  have hana' : AnalyticOnNhd ℂ (fun y => f y - f x) (Metric.ball x R) :=
    hana.sub analyticOnNhd_const
  have hbound' : ∀ y ∈ Metric.ball x R, ‖(fun y => f y - f x) y‖ ≤ M :=
    fun y hy => hbound y hy
  have hmain := real_iteratedFDeriv_bound_of_analytic_ball (f := fun y => f y - f x)
    (x := x) (R := R) (M := M) (δ := R / ((N : ℝ) + 1)) hM hδ hana' hbound' r hxr
  have hcf : ContDiffAt ℝ r f x :=
    ((hana x hx).contDiffAt (n := r)).restrict_scalars (𝕜 := ℝ)
  have hsub : iteratedFDeriv ℝ r (fun y => f y - f x) x = iteratedFDeriv ℝ r f x := by
    have hfun : (fun y => f y - f x) = f - (fun _ => f x) := rfl
    rw [hfun, iteratedFDeriv_sub_apply hcf contDiffAt_const, iteratedFDeriv_const_of_ne hr0]
    simp
  have hre : (fun y => (f y).re) = Complex.reCLM ∘ f := by
    funext y
    simp
  have hreCLM : ‖(Complex.reCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul, Complex.reCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  have hcomp : ‖iteratedFDeriv ℝ r (Complex.reCLM ∘ f) x‖ ≤ ‖iteratedFDeriv ℝ r f x‖ := by
    rw [Complex.reCLM.iteratedFDeriv_comp_left hcf (i := r) le_rfl]
    calc ‖Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ r f x)‖
        ≤ ‖(Complex.reCLM : ℂ →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ r f x‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ r f x‖ := mul_le_mul_of_nonneg_right hreCLM (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ r f x‖ := one_mul _
  have htwo : 2 / (R / ((N : ℝ) + 1)) = 2 * ((N : ℝ) + 1) / R := by
    rw [div_div_eq_mul_div]
  rw [hsub, htwo] at hmain
  rw [hre]
  exact hcomp.trans hmain

end Hilbert16.AdditiveA
