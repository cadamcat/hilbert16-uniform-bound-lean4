import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The clock remainder is bounded on a restricted chart
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}
  {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}

/- Proof sketch. `(Y.restrict ρ hρ).clock.value = Y.clock.value` (definitional, `FlagOrdinaryExtension.restrict`) and `(Y.restrict ρ hρ).ordinaryDomain ⊆ Metric.ball (complexify b) ρ` (`LayerChartData.restrict_ordinaryDomain`). `Metric.closedBall (complexify b) ρ ⊆ Metric.ball (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain ⊆ Y.clock.domain`, where `Y.clock.value` is continuous (`Y.clock.analytic.continuousOn`); `ProperSpace` gives compactness of the closed ball (`isCompact_closedBall`) and `IsCompact.exists_bound_of_continuousOn`. -/
/-- The clock remainder of restricted layer chart data is bounded on its ordinary domain when the doubled ball lies in the unrestricted domain. -/
theorem LayerChartData.exists_restrict_clock_bound (Y : LayerChartData A E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain) :
    ∃ K₀ : ℝ, ∀ w ∈ (Y.restrict ρ hρ).ordinaryDomain, ‖(Y.restrict ρ hρ).clock.value w‖ ≤ K₀ := by
  have hsub : Metric.closedBall (complexify b) ρ ⊆ Y.clock.domain := by
    have hball_sub : Metric.closedBall (complexify b) ρ ⊆ Metric.ball (complexify b) (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith)
    have hord : Metric.closedBall (complexify b) ρ ⊆ Y.ordinaryDomain := hball_sub.trans hball
    exact fun w hw => (hord hw).1.2
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (complexify b) ρ).exists_bound_of_continuousOn
    (fun w hw => (Y.clock.analytic w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨K₀, fun w hw =>
    hK₀ w (Metric.ball_subset_closedBall (LayerChartData.restrict_ordinaryDomain Y ρ hρ hw).2)⟩

end Hilbert16.OneRateLayers
