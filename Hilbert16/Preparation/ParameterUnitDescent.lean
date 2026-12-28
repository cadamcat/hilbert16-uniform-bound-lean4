import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Preparation.RealUnitDescent
import Hilbert16.Preparation.Statements
/-!
# Real analytic units in parameterized factorizations

Taking real parts descends a complex-valued analytic unit in a factorization
by real polynomials. The restriction to the last-coordinate axis determines
its nonzero real value at the origin.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A complex-valued analytic unit in a real polynomial factorization descends by real parts. -/
theorem real_unit_descent {n : ℕ}
    {P : Space n → Polynomial ℝ} {U : Space n × ℝ → ℂ}
    {f : Space n × ℝ → ℝ}
    (hP : P 0 ≠ 0) (hU : AnalyticAt ℝ U 0) (hU0 : U 0 ≠ 0)
    (hfactor : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      (f z : ℂ) = (((P z.1).eval z.2 : ℝ) : ℂ) * U z) :
    AnalyticAt ℝ (fun z => (U z).re) 0 ∧
      (U 0).re ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
        (U z).re ≠ 0 ∧ f z = (P z.1).eval z.2 * (U z).re := by
  have haxis : AnalyticAt ℝ (fun t : ℝ => U (0, t)) 0 :=
    hU.comp_of_eq ((ContinuousLinearMap.inr ℝ (Space n) ℝ).analyticAt 0)
      (map_zero (ContinuousLinearMap.inr ℝ (Space n) ℝ))
  have htend : Tendsto (fun t : ℝ => ((0 : Space n), t))
      (𝓝 (0 : ℝ)) (𝓝 (0 : Space n × ℝ)) := by
    have hc : Continuous (fun t : ℝ => ((0 : Space n), t)) :=
      continuous_const.prodMk continuous_id
    exact hc.tendsto 0
  have haxisfactor : ∀ᶠ t in 𝓝 (0 : ℝ),
      (f (0, t) : ℂ) = (((P 0).eval t : ℝ) : ℂ) * U (0, t) := by
    filter_upwards [htend.eventually hfactor] with t ht
    exact ht
  have hunit : (U 0).re ≠ 0 :=
    (real_unit_value_of_polynomial_factorization hP haxis.continuousAt hU0
      haxisfactor).2
  have hre : AnalyticAt ℝ (fun z : Space n × ℝ => (U z).re) 0 :=
    (Complex.reCLM.analyticAt (U 0)).comp (f := U) (x := 0) hU
  refine ⟨hre, hunit, ?_⟩
  filter_upwards [hre.continuousAt.eventually_ne hunit, hfactor] with z hz hf
  refine ⟨hz, ?_⟩
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re hf

end Hilbert16.Preparation
