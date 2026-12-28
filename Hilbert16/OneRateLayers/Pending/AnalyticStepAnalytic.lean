import Hilbert16.OneRateLayers.AnalyticStep
/-!
# The step profile is real analytic
-/

noncomputable section

namespace Hilbert16.OneRateLayers

/- Proof sketch. `analyticStep v = 1 / (1 + exp (-2 * sinh v))`; `Real.sinh` and `Real.exp` are analytic
everywhere (`analyticAt_sinh`/`Real.analyticOnNhd_sinh`, `analyticAt_rexp`, or via `Real.sinh_eq` and
`contDiff`-free analyticity of `Real.exp`); compositions, products by constants and sums are analytic, and
the denominator `1 + exp (...) > 0` is nonzero, so `AnalyticAt.div` (or `.inv`) applies at every point. -/
/-- The step profile is real analytic on the whole line. -/
theorem analyticOnNhd_analyticStep : AnalyticOnNhd ℝ analyticStep Set.univ := by
  intro v _
  change AnalyticAt ℝ (fun v => 1 / (1 + Real.exp (-2 * Real.sinh v))) v
  have hne : 1 + Real.exp (-2 * Real.sinh v) ≠ 0 := by
    positivity
  fun_prop

end Hilbert16.OneRateLayers
