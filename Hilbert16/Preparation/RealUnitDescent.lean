import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Perfect
/-!
# Real values of polynomial factorization units

If a continuous complex factor multiplies a nonzero real polynomial to
give real values near the origin, its value at the origin is real.
A nonzero complex unit therefore has nonzero real part there.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A nonzero unit in a real polynomial factorization has a real, nonzero base value. -/
theorem real_unit_value_of_polynomial_factorization
    {P : Polynomial ℝ} {U : ℝ → ℂ} {f : ℝ → ℝ}
    (hP : P ≠ 0) (hU : ContinuousAt U 0) (hU0 : U 0 ≠ 0)
    (hfactor : ∀ᶠ t in 𝓝 (0 : ℝ),
      (f t : ℂ) = ((P.eval t : ℝ) : ℂ) * U t) :
    (U 0).im = 0 ∧ (U 0).re ≠ 0 := by
  have hnz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), P.eval t ≠ 0 :=
    (Polynomial.eventually_eval_ne_zero_cofinite hP).filter_mono (nhdsNE_le_cofinite 0)
  have him : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (U t).im = 0 := by
    filter_upwards [hnz, hfactor.filter_mono nhdsWithin_le_nhds] with t ht hf
    have he : P.eval t * (U t).im = 0 := by
      simpa only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        zero_mul, add_zero] using (congrArg Complex.im hf).symm
    exact (mul_eq_zero.mp he).resolve_left ht
  have hlim : Tendsto (fun t : ℝ => (U t).im)
      (𝓝[≠] (0 : ℝ)) (𝓝 (U 0).im) :=
    (Complex.continuous_im.continuousAt.comp hU).tendsto.mono_left nhdsWithin_le_nhds
  have him0 : (U 0).im = 0 :=
    tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds him
  exact ⟨him0, fun hre => hU0 (Complex.ext hre him0)⟩

end Hilbert16.Preparation
