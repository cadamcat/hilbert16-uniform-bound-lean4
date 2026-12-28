import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.OfScalars
import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

The function is differentiable on the ball and continuous on its closure. Use its Cauchy power series at0 and identify each coefficient with the normalized iterated derivative. Its expansion sums to f(h) at every point strictly inside the ball.
Constants: same displayed radius R, no loss depending on the function. -/
theorem gevrey_taylor_hasSum (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) :
    ∀ h, ‖h‖ < R → HasSum (fun q => gevreyTaylorCoefficient f q * h ^ q) (f h) := by
  intro h hh
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 R) :=
    hf.differentiableOn.mono Metric.ball_subset_closedBall
  have hmem : h ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball]
    simpa using hh
  convert Complex.hasSum_taylorSeries_on_ball
    (c := (0 : ℂ)) (r := R) (z := h) hdiff hmem using 1 with q
  ext q
  simp [gevreyTaylorCoefficient, div_eq_mul_inv, smul_eq_mul]
  ring

end Hilbert16.MixedLayers
