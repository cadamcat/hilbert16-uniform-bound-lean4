import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Ordinary coefficients of the retained rational formula are analytic. Source: `08-mixed.tex:120–126,664–675,1170–1175`. -/
theorem fastPreChart_pole_coefficients {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      AnalyticOnNhd ℂ (fastPoleRatio g (fastExtension D)).unit (fastChartData A).ordinaryDomain ∧
        (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
            AnalyticOnNhd ℂ ((fastPoleRatio g (fastExtension D)).numerator t) (fastChartData A).ordinaryDomain) ∧
          ∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
            AnalyticOnNhd ℂ ((fastPoleRatio g (fastExtension D)).denominator t) (fastChartData A).ordinaryDomain := by
  intro ν hν
  constructor
  · let E := fastExtension D
    let Y := fastChartData A
    have hdom : Y.ordinaryDomain ⊆ E.domain := by
      intro w hw
      simpa [E] using hw.1.1.1
    have hBg₁ : AnalyticOnNhd ℂ (fun w => E.background w (g.leadingNode 1)) Y.ordinaryDomain :=
      (E.background_analytic (g.leadingNode 1)).mono hdom
    have hBg₀ : AnalyticOnNhd ℂ (fun w => E.background w (g.leadingNode 0)) Y.ordinaryDomain :=
      (E.background_analytic (g.leadingNode 0)).mono hdom
    have hBgᵣ : AnalyticOnNhd ℂ (fun w => E.background w g.ratioNode) Y.ordinaryDomain :=
      (E.background_analytic g.ratioNode).mono hdom
    have hExp : AnalyticOnNhd ℂ
        (fun w => Complex.exp (E.background w (g.leadingNode 1) -
          E.background w (g.leadingNode 0) - E.background w g.ratioNode)) Y.ordinaryDomain :=
      ((hBg₁.sub hBg₀).sub hBgᵣ).cexp
    have hConst : AnalyticOnNhd ℂ
        (fun _ : ComplexSpace n => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ))
        Y.ordinaryDomain := analyticOnNhd_const
    change AnalyticOnNhd ℂ
      (fun w => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) *
        Complex.exp (E.background w (g.leadingNode 1) -
          E.background w (g.leadingNode 0) - E.background w g.ratioNode)) Y.ordinaryDomain
    exact hConst.mul hExp
  · constructor
    · intro t
      exact analyticOnNhd_const
    · intro t
      exact analyticOnNhd_const

end Hilbert16.MixedLayers
