import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.FastEndpointChargeSupport
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.Core
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalConstant
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalFiberOne
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalGraph
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointGevrey
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseRelativeMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.Assembly
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNext
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRelativeMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse
import Hilbert16.MixedLayers.Weighted.Pending.InverseSlopeDiskGevrey
import Hilbert16.MixedLayers.Weighted.Pending.InverseSlopeDiskNormal
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# The natural-charge stage comparison on a ball

The cross-stage estimate behind the natural branch of `fastPreChart_stage_close`: on bin `p`
the stage-false value (the cutoff chart charge term at the retained ratio) and the stage-true value (the Gevrey
truncation of the endpoint recipe in the inverse ratio) differ by `K δ^{-N} W^N e^{-a 2^p}` on a ball of radius
`c₀ δ / (W^{m+1} 2^p)` about a transverse, separated point of both stage rooms whose scales from band `k + 1` on are at
most `W`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Natural-charge closure on a ball: the difference of the two stage extractions at the extraction point is
analytic on the ball of radius `c₀ δ / (W^{m+1} 2^p)` about `x` and bounded there by `K δ^{-N₁} W^{N₁} exp (-(a' 2^p))`.
The ball radius uses the separation margin `δ` of the ratio, the bin `p` and the bound `W` of the scales from band
`k + 1` on. Source: `08-mixed.tex:664–670,707–768,1056–1137`. -/
theorem fastPreChart_natural_ball_bound (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hnat : ∃ r : ℕ, (r : ℝ) = ν)
    (α : Space (g.ratioNode.val + 1)) :
    ∃ (K : ℝ) (a' : ℝ) (c₀ : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < a' ∧ 0 < c₀ ∧
      ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ W → 0 < delta → delta ≤ 1 → ((fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
              poleRatioSector (1 / 256)
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) ∧
              (fastPoleLattices S ν).Separated
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) delta) →
              poleRatioTransverse
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) →
              complexOrdinaryPart x ∈ κ.box →
          x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extractDomain (g.ratioNode.val + 1) →
            x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))).extractDomain (g.ratioNode.val + 1) →
              binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
              (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count), ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (g.ratioNode.val + 1) t x‖ ≤ W) →
                  AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y - ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y)
                      (Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p))) ∧
                    ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)),
                      ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y - ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y‖ ≤ K * delta⁻¹ ^ N₁ * W ^ N₁ * Real.exp (-(a' * 2 ^ p)) :=
  fastPreChart_natural_ball_bound_core h g Φ κ aword ν hν hnat α

end Hilbert16.MixedLayers
