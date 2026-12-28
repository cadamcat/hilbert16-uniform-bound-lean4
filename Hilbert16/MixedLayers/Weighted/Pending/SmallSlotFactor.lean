import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotFactor
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The ordinary factors of the small-damping slots are analytic on the chart data domain.
Source: `08-mixed.tex:105–127,529–538,691–705`. -/
theorem smallSlotFactor_analytic {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E) (ν : ℝ)
    (s : FastSlot m) : AnalyticOnNhd ℂ (smallSlotFactor g Y ν s) Y.ordinaryDomain := by
  have hbg (l : Fin m) :
      AnalyticOnNhd ℂ (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).mono (by
      intro w hw
      exact hw.1.1.1)
  have hneg (l : Fin m) :
      AnalyticOnNhd ℂ (fun w => -E.background w l) Y.ordinaryDomain := by
    simpa only [neg_one_mul] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : ComplexSpace n => (-1 : ℂ)) Y.ordinaryDomain).mul (hbg l)
  have hclock0 : AnalyticOnNhd ℂ (Y.clock 0).value Y.ordinaryDomain :=
    (Y.clock 0).analytic.mono (by
      intro w hw
      exact hw.1.1.2)
  have hclock1 : AnalyticOnNhd ℂ (Y.clock 1).value Y.ordinaryDomain :=
    (Y.clock 1).analytic.mono (by
      intro w hw
      exact hw.1.2)
  have hclock (c : Fin 2) : AnalyticOnNhd ℂ (Y.clock c).value Y.ordinaryDomain := by
    fin_cases c
    · exact hclock0
    · exact hclock1
  let ω : ℝ := smallOmega S
  cases s with
  | charge =>
      have harg : AnalyticOnNhd ℂ
          (fun w => (smallLeadPower S ν : ℂ) * E.background w (g.leadingNode d) -
            (fastChargeWeight ν : ℂ) * (Y.clock d).value w +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) *
              (Y.clock (otherMixedClock d)).value w) Y.ordinaryDomain := by
        exact ((analyticOnNhd_const.mul (hbg (g.leadingNode d))).sub
          (analyticOnNhd_const.mul (hclock d))).add
          (analyticOnNhd_const.mul (hclock (otherMixedClock d)))
      exact harg.cexp
  | shift =>
      change AnalyticOnNhd ℂ
        (fun w => Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock d)).value w)) _
      exact (analyticOnNhd_const.mul (hclock (otherMixedClock d))).cexp
  | shiftNode l =>
      change AnalyticOnNhd ℂ
        (fun w => (g.clockRow (otherMixedClock d) l : ℂ) *
          Complex.exp (E.background w l - (ω : ℂ) * (Y.clock (otherMixedClock d)).value w)) _
      exact analyticOnNhd_const.mul
        (((hbg l).sub (analyticOnNhd_const.mul (hclock (otherMixedClock d)))).cexp)
  | shiftOrdinary =>
      change AnalyticOnNhd ℂ
        (fun w => (Y.clock (otherMixedClock d)).value w *
          Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock d)).value w)) _
      exact (hclock (otherMixedClock d)).mul
        ((analyticOnNhd_const.mul (hclock (otherMixedClock d))).cexp)
  | inverse =>
      change AnalyticOnNhd ℂ (fun w => Complex.exp (-E.background w g.ratioNode)) _
      exact (hneg g.ratioNode).cexp
  | thetaNode c l =>
      change AnalyticOnNhd ℂ
        (fun w => Complex.exp (E.background w l - E.background w (g.leadingNode c))) _
      exact ((hbg l).sub (hbg (g.leadingNode c))).cexp
  | thetaOrdinary c =>
      change AnalyticOnNhd ℂ
        (fun w => (Y.clock c).value w * Complex.exp (-E.background w (g.leadingNode c))) _
      exact (hclock c).mul ((hneg (g.leadingNode c)).cexp)
  | leadInverse c =>
      change AnalyticOnNhd ℂ (fun w => Complex.exp (-E.background w (g.leadingNode c))) _
      exact (hneg (g.leadingNode c)).cexp

end Hilbert16.MixedLayers
