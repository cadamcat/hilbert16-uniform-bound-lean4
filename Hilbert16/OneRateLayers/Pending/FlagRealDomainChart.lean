import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# The real packet domain lies in the chart
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. Unfold `RealFlagCoordinates.domain`; ordinary part: `Metric.ball_subset_closedBall` then `E.ball_inside`; free part: `hV`. -/
/-- The real packet domain lies in the chart domain. -/
theorem flagRealDomain_subset (E : FlagChartExtension C) {V : Set (Space k)}
    (hV : V ⊆ C.freeDomain) : flagRealDomain E V ⊆ C.domain := by
  intro x hx
  exact ⟨E.ball_inside (Metric.ball_subset_closedBall hx.1), hV hx.2⟩

end Hilbert16.OneRateLayers
