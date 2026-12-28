import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. The ratio unit is a constant multiple of the exponential of a difference of three analytic
background functions, so it is analytic on `E.domain` and hence on the ordinary domain. The numerator and
denominator coefficients are constants. -/
/-- Ordinary coefficients of the retained rational formula are analytic. Source: `08-mixed.tex:120–126,664–675,1170–1175`. -/
theorem smallPreChart_pole_coefficients {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      AnalyticOnNhd ℂ (fastPoleRatio g (fastExtension D)).unit (fastChartData A).ordinaryDomain ∧
        (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
            AnalyticOnNhd ℂ ((fastPoleRatio g (fastExtension D)).numerator t) (fastChartData A).ordinaryDomain) ∧
          ∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
            AnalyticOnNhd ℂ ((fastPoleRatio g (fastExtension D)).denominator t) (fastChartData A).ordinaryDomain := by
  have hunit : AnalyticOnNhd ℂ (g.ratioUnit (fastExtension D)) (fastExtension D).domain := by
    change AnalyticOnNhd ℂ
      (fun w => ((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) *
        Complex.exp ((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode 1) -
            (fastExtension D).background w g.ratioNode)) _
    exact analyticOnNhd_const.mul
      (((((fastExtension D).background_analytic (g.leadingNode 0)).sub
        ((fastExtension D).background_analytic (g.leadingNode 1))).sub
          ((fastExtension D).background_analytic g.ratioNode)).cexp)
  intro ν hν
  refine ⟨?_, ?_, ?_⟩
  · change AnalyticOnNhd ℂ (g.ratioUnit (fastExtension D)) (fastChartData A).ordinaryDomain
    exact hunit.mono (by
      intro w hw
      exact hw.1.1.1)
  · intro t
    exact analyticOnNhd_const
  · intro t
    exact analyticOnNhd_const

end Hilbert16.MixedLayers
