import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotFactor
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastSlotFactor_continuousOn_closedBall
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ω ν : ℝ) {ρ : ℝ}
    (hball : Metric.closedBall (complexify b) ρ ⊆ Y.ordinaryDomain) (s : FastSlot m) :
    ContinuousOn (fastSlotFactor g Y ω ν s) (Metric.closedBall (complexify b) ρ) := by
  have hE (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (complexify b) ρ) : w ∈ E.domain := by
    have h := hball hw
    change w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩ ⋂ j, (Y.bounded j).domain at h
    exact h.1.1.1
  have hclock (c : Fin 2) (w : ComplexSpace n)
      (hw : w ∈ Metric.closedBall (complexify b) ρ) : w ∈ (Y.clock c).domain := by
    have h := hball hw
    change w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩ ⋂ j, (Y.bounded j).domain at h
    fin_cases c
    · exact h.1.1.2
    · exact h.1.2
  have hbackground (l : Fin m) :
      ContinuousOn (fun w => E.background w l) (Metric.closedBall (complexify b) ρ) := by
    intro w hw
    exact (E.background_analytic l w (hE w hw)).continuousAt.continuousWithinAt
  have hclockContinuous (c : Fin 2) :
      ContinuousOn (fun w => (Y.clock c).value w) (Metric.closedBall (complexify b) ρ) := by
    intro w hw
    exact ((Y.clock c).analytic w (hclock c w hw)).continuousAt.continuousWithinAt
  cases s <;> simp only [fastSlotFactor] <;> fun_prop

/-- The factors of the fast presentation are bounded on the restricted chart domain.
Source: `08-mixed.tex:105–127,438–517`. -/
theorem fastFactor_bound_restrict {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ K₁ : ℝ, ∀ w ∈ ((fastExtension D).restrict κ.radius κ.radius_pos).domain,
      ∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t w‖ ≤ K₁ := by
  classical
  change ∃ K₁ : ℝ, ∀ w ∈ ((fastExtension D).restrict κ.radius κ.radius_pos).domain,
    ∀ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w‖ ≤ K₁
  let Y := fastChartData A
  have hclosed : Metric.closedBall (complexify b) κ.radius ⊆ Y.ordinaryDomain := by
    change Metric.closedBall (fun j => (b j : ℂ)) κ.radius ⊆ Y.ordinaryDomain
    have hsub : Metric.closedBall (fun j => (b j : ℂ)) κ.radius ⊆
        Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos])
    exact hsub.trans (by simpa [Y] using κ.ball_inside)
  have hfactor_continuous (t : Fin (Fintype.card (FastSlotIndex g))) :
      ContinuousOn
        (fastSlotFactor g Y (fastOmega S) ν ((fastSlotEquiv g).symm t).1)
        (Metric.closedBall (complexify b) κ.radius) := by
    exact fastSlotFactor_continuousOn_closedBall g Y (fastOmega S) ν hclosed _
  choose Kt hKt using fun t : Fin (Fintype.card (FastSlotIndex g)) =>
    (isCompact_closedBall (complexify b) κ.radius).exists_bound_of_continuousOn
      (hfactor_continuous t)
  refine ⟨∑ t, |Kt t|, fun w hw t => ?_⟩
  have hwball : w ∈ Metric.ball (complexify b) κ.radius := by
    exact (fastExtension D).restrict_domain κ.radius κ.radius_pos hw
  have hwclosed : w ∈ Metric.closedBall (complexify b) κ.radius :=
    Metric.ball_subset_closedBall hwball
  have hbound := hKt t w hwclosed
  change ‖fastSlotFactor g Y (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w‖ ≤ _
  calc
    ‖fastSlotFactor g Y (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w‖ ≤ Kt t := hbound
    _ ≤ |Kt t| := le_abs_self _
    _ ≤ ∑ t', |Kt t'| :=
      Finset.single_le_sum (f := fun t' => |Kt t'|)
        (fun t' _ => abs_nonneg _) (Finset.mem_univ t)

end Hilbert16.MixedLayers
