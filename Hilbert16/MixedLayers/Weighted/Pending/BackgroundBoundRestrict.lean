import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The chart backgrounds are bounded on the restricted chart domain when twice its ball lies in the chart domain.
Source: `02-flags.tex:25–49`; `04-calculus.tex:141–158`. -/
theorem exists_background_bound_restrict (E : FlagChartExtension D) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (fun j => (b j : ℂ)) (2 * ρ) ⊆ E.domain) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ (E.restrict ρ hρ).domain, ∀ l, ‖E.background w l‖ ≤ B := by
  change Metric.ball (complexify b) (2 * ρ) ⊆ E.domain at hball
  let K := Metric.closedBall (complexify b) ρ
  have hK : K ⊆ E.domain := by
    intro w hw
    have hdist : dist w (complexify b) ≤ ρ := Metric.mem_closedBall.mp hw
    apply hball
    apply Metric.mem_ball.mpr
    linarith
  have hcont : ContinuousOn E.background K := by
    rw [continuousOn_pi]
    intro l
    exact (E.background_analytic l).continuousOn.mono hK
  obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b) ρ).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro w hw l
  have hwball : w ∈ Metric.ball (complexify b) ρ := E.restrict_domain ρ hρ hw
  have hwclosed : w ∈ K := Metric.ball_subset_closedBall hwball
  exact (norm_le_pi_norm (E.background w) l).trans ((hC w hwclosed).trans (le_max_left _ _))

end Hilbert16.MixedLayers
