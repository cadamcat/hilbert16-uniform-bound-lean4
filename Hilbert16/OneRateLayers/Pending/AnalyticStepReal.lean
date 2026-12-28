import Hilbert16.OneRateLayers.AnalyticStep
/-!
# The complex step at real points
-/

noncomputable section

namespace Hilbert16.OneRateLayers



/-- The holomorphic step agrees with the real step at real points. -/
theorem analyticStepC_ofReal (v : ℝ) : analyticStepC (v : ℂ) = (analyticStep v : ℂ) := by
  unfold analyticStepC analyticStep
  push_cast
  rfl

end Hilbert16.OneRateLayers
