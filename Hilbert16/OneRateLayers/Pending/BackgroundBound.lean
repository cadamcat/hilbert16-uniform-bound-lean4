import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Chart backgrounds are bounded on small balls
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Proof sketch. `closedBall (complexify b) ρ` is compact (finite-dimensional, `isCompact_closedBall`) and contained in `ball (complexify b) (2ρ) ⊆ E.domain`; each `E.background · l` is analytic hence continuous there (`E.background_analytic l`), so bounded (`IsCompact.exists_bound_of_continuousOn`); take the maximum over the finitely many `l` (`Finset.sup'` or a sum of the bounds). -/
/-- The chart backgrounds are bounded on a ball whose doubled ball lies in the chart domain. -/
theorem exists_background_ball_bound (E : FlagChartExtension C) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (2 * ρ) ⊆ E.domain) :
    ∃ K_B : ℝ, ∀ w ∈ Metric.ball (complexify b) ρ, ∀ l, ‖E.background w l‖ ≤ K_B := by
  have hlt : ρ < 2 * ρ := by linarith
  -- the closed ball of radius `ρ` lies in the doubled open ball, hence in the chart domain
  have hsub : Metric.closedBall (complexify b) ρ ⊆ E.domain :=
    (Metric.closedBall_subset_ball hlt).trans hball
  -- the vector of backgrounds is continuous on that set: each coordinate is analytic on `E.domain`
  have hcont : ContinuousOn (fun w : ComplexSpace n => E.background w)
      (Metric.closedBall (complexify b) ρ) :=
    continuousOn_pi.2 fun l => (E.background_analytic l).continuousOn.mono hsub
  -- a closed ball is compact in a proper space, so the continuous vector map is bounded there
  obtain ⟨K, hK⟩ :=
    (isCompact_closedBall (complexify b) ρ).exists_bound_of_continuousOn hcont
  refine ⟨K, fun w hw l => ?_⟩
  -- one coordinate is at most the sup norm of the vector
  exact (norm_le_pi_norm (E.background w) l).trans (hK w (Metric.ball_subset_closedBall hw))

end Hilbert16.OneRateLayers
