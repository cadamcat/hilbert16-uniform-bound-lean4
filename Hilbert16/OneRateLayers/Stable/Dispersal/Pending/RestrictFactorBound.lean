import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# The stable factors are bounded on a restricted chart

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

/- Proof sketch. `stableFactor (Y.restrict ρ hρ) t = stableFactor Y t` (the restricted chart has the same backgrounds and the restricted data the same clock value: definitional). `(Y.restrict ρ hρ).ordinaryDomain ⊆ Metric.ball (complexify b) ρ` (`StableChartData.restrict_ordinaryDomain`), `Metric.closedBall (complexify b) ρ ⊆ Metric.ball (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain`, on which each `stableFactor Y t` is continuous (`analyticOnNhd_stableFactor Y t`); compactness of the closed ball (`isCompact_closedBall`, `IsCompact.exists_bound_of_continuousOn`) and the maximum over the finitely many `t`. -/
/-- The holomorphic factors of the stable small arguments are bounded on the ordinary domain of restricted chart data when the doubled ball lies in the unrestricted domain. -/
theorem exists_stableFactor_restrict_bound (Y : StableChartData A E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain) :
    ∃ K₁ : ℝ, ∀ w ∈ (Y.restrict ρ hρ).ordinaryDomain, ∀ t, ‖stableFactor (Y.restrict ρ hρ) t w‖ ≤ K₁ := by
  classical
  have hball_sub : Metric.closedBall (complexify b) ρ ⊆ Metric.ball (complexify b) (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hclosed : Metric.closedBall (complexify b) ρ ⊆ Y.ordinaryDomain :=
    hball_sub.trans hball
  have hbound (t : Fin (m + 3)) : ∃ Kt : ℝ,
      ∀ w ∈ Metric.closedBall (complexify b) ρ, ‖stableFactor Y t w‖ ≤ Kt := by
    have hcont : ContinuousOn (stableFactor Y t) (Metric.closedBall (complexify b) ρ) := by
      intro w hw
      exact (analyticOnNhd_stableFactor Y t w (hclosed hw)).continuousAt.continuousWithinAt
    exact (isCompact_closedBall (complexify b) ρ).exists_bound_of_continuousOn hcont
  choose Kt hKt using hbound
  let K₁ : ℝ := ∑ t : Fin (m + 3), max (Kt t) 0
  have hcommon (t : Fin (m + 3)) : Kt t ≤ K₁ := by
    calc
      Kt t ≤ max (Kt t) 0 := le_max_left _ _
      _ ≤ ∑ s : Fin (m + 3), max (Kt s) 0 :=
        Finset.single_le_sum (fun s _ => le_max_right _ _) (Finset.mem_univ t)
  refine ⟨K₁, fun w hw t => ?_⟩
  have hwball : w ∈ Metric.ball (complexify b) ρ :=
    (StableChartData.restrict_ordinaryDomain Y ρ hρ hw).2
  have hwclosed : w ∈ Metric.closedBall (complexify b) ρ := Metric.ball_subset_closedBall hwball
  have hfactor : stableFactor (Y.restrict ρ hρ) t w = stableFactor Y t w := rfl
  rw [hfactor]
  exact (hKt t w hwclosed).trans (hcommon t)

end Hilbert16.OneRateLayers
