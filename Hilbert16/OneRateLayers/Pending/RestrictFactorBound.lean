import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerFactorAnalytic
/-!
# The layer factors are bounded on a restricted chart
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}
  {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}

/-- The holomorphic factors on a restricted chart agree with those on the unrestricted chart. -/
private lemma layerFactor_restrict_eq (Y : LayerChartData A E) (ρ : ℝ) (hρ : 0 < ρ)
    (t : Fin (m + 3)) (w : ComplexSpace n) :
    layerFactor (Y.restrict ρ hρ) t w = layerFactor Y t w := rfl

/- Proof sketch. `layerFactor (Y.restrict ρ hρ) t = layerFactor Y t` (the restricted chart has the same backgrounds and the restricted data the same clock value: definitional). `(Y.restrict ρ hρ).ordinaryDomain ⊆ Metric.ball (complexify b) ρ` (`LayerChartData.restrict_ordinaryDomain`), `Metric.closedBall (complexify b) ρ ⊆ Metric.ball (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain`, on which each `layerFactor Y t` is continuous (`analyticOnNhd_layerFactor Y t`); compactness of the closed ball (`isCompact_closedBall`, `IsCompact.exists_bound_of_continuousOn`) and the maximum over the finitely many `t`. -/
/-- The holomorphic factors of the layer small arguments are bounded on the ordinary domain of restricted chart data when the doubled ball lies in the unrestricted domain. -/
theorem exists_layerFactor_restrict_bound (Y : LayerChartData A E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain) :
    ∃ K₁ : ℝ, ∀ w ∈ (Y.restrict ρ hρ).ordinaryDomain, ∀ t, ‖layerFactor (Y.restrict ρ hρ) t w‖ ≤ K₁ := by
  have hsub : Metric.closedBall (complexify b) ρ ⊆ Y.ordinaryDomain := by
    have hball_sub : Metric.closedBall (complexify b) ρ ⊆ Metric.ball (complexify b) (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith)
    exact hball_sub.trans hball
  have hbound_t (t : Fin (m + 3)) :
      ∃ C : ℝ, ∀ w ∈ Metric.closedBall (complexify b) ρ, ‖layerFactor Y t w‖ ≤ C := by
    have hcont : ContinuousOn (layerFactor Y t) (Metric.closedBall (complexify b) ρ) :=
      fun w hw => (analyticOnNhd_layerFactor Y t w (hsub hw)).continuousAt.continuousWithinAt
    exact (isCompact_closedBall (complexify b) ρ).exists_bound_of_continuousOn hcont
  choose C hC using hbound_t
  let K₁ : ℝ := Finset.sum Finset.univ (fun t => max (C t) 0)
  refine ⟨K₁, fun w hw t => ?_⟩
  have hw_ball : w ∈ Metric.ball (complexify b) ρ :=
    (LayerChartData.restrict_ordinaryDomain Y ρ hρ hw).2
  have hw_closed : w ∈ Metric.closedBall (complexify b) ρ :=
    Metric.ball_subset_closedBall hw_ball
  have hle1 : ‖layerFactor Y t w‖ ≤ C t := hC t w hw_closed
  have hle2 : C t ≤ max (C t) 0 := le_max_left (C t) 0
  have hle3 : max (C t) 0 ≤ K₁ :=
    Finset.single_le_sum (fun i _ => le_max_right (C i) 0) (Finset.mem_univ t)
  rw [layerFactor_restrict_eq]
  exact hle1.trans (hle2.trans hle3)

end Hilbert16.OneRateLayers
