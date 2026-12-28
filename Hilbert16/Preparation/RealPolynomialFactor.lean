import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Convex
import Hilbert16.Preparation.ComplexificationUniqueness
import Hilbert16.Preparation.PolynomialFactorUniqueness
/-!
# Reality of prepared polynomial factors

A monic prepared factor of a holomorphic function that is real on the real
axis has conjugation-fixed coefficients. Root containment permits uniqueness
to compare the original factorization with its conjugate reflection.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A monic factor with all roots in the preparation ball is fixed by conjugation. -/
theorem monic_factor_fixed_by_conj_of_real_slice
    {P : Polynomial ℂ} {F U : ℂ → ℂ} {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hP : P.Monic)
    (hroots : ∀ z, P.IsRoot z → z ∈ Metric.ball (0 : ℂ) r)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hU : AnalyticOnNhd ℂ U (Metric.ball 0 r))
    (hUnz : ∀ z ∈ Metric.ball (0 : ℂ) r, U z ≠ 0)
    (hfactor : Set.EqOn F (fun z => P.eval z * U z) (Metric.ball 0 r))
    (hext : ∀ᶠ x : ℝ in 𝓝 0, F (x : ℂ) = (f x : ℂ)) :
    P.map (starRingEnd ℂ) = P := by
  have hzero : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hballstar {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
      star z ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_star] using hz
  have hreflect {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Metric.ball 0 r)) :
      AnalyticOnNhd ℂ (fun z => star (G (star z))) (Metric.ball 0 r) := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    intro z hz
    have hd : DifferentiableAt ℂ (fun z => star (G (star z))) z := by
      simpa only [Function.comp_def, Complex.star_def, Complex.conj_conj] using
        (hG (star z) (hballstar hz)).differentiableAt.conj_conj
    exact hd.differentiableWithinAt
  have hFstar := hreflect hF
  have hUstar := hreflect hU
  have hsame : F =ᶠ[𝓝 (0 : ℂ)] (fun z => star (F (star z))) := by
    apply complexification_unique (hF 0 hzero) (hFstar 0 hzero)
    filter_upwards [hext] with t ht
    simp only [Complex.star_def, Complex.conj_ofReal, ht]
  have hsym : Set.EqOn F (fun z => star (F (star z))) (Metric.ball 0 r) :=
    hF.eqOn_of_preconnected_of_eventuallyEq hFstar
      (convex_ball (0 : ℂ) r).isPreconnected hzero hsame
  let Q := P.map (starRingEnd ℂ)
  have hQeval (z : ℂ) : Q.eval z = star (P.eval (star z)) := by
    simpa only [starRingEnd_apply, star_star] using
      (Polynomial.eval_map_apply (p := P) (f := starRingEnd ℂ) (star z))
  have hQroots : ∀ z, Q.IsRoot z → z ∈ Metric.ball (0 : ℂ) r := by
    intro z hz
    change Q.eval z = 0 at hz
    have hPr : P.IsRoot (star z) := by
      change P.eval (star z) = 0
      exact star_eq_zero.mp ((hQeval z).symm.trans hz)
    simpa only [star_star] using hballstar (hroots (star z) hPr)
  have hUstarnz : ∀ z ∈ Metric.ball (0 : ℂ) r, star (U (star z)) ≠ 0 := by
    intro z hz
    simpa only [ne_eq, star_eq_zero] using hUnz (star z) (hballstar hz)
  have hfactorQ : Set.EqOn F (fun z => Q.eval z * star (U (star z)))
      (Metric.ball 0 r) := by
    intro z hz
    calc
      F z = star (F (star z)) := hsym hz
      _ = star (P.eval (star z) * U (star z)) :=
        congrArg (star : ℂ → ℂ) (hfactor (hballstar hz))
      _ = Q.eval z * star (U (star z)) := by simp only [hQeval, star_mul, mul_comm]
  exact monic_eq_of_analytic_unit_factorizations
    (hP.map (starRingEnd ℂ)) hP Metric.isOpen_ball hQroots hroots
    hUstar hU hUstarnz hUnz hfactorQ hfactor

end Hilbert16.Preparation
