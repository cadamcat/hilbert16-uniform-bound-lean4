import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The ordinary factors of the slots are analytic on the chart data domain.
Source: `08-mixed.tex:105–127,1041–1048`. -/
theorem fastSlotFactor_analytic {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E) (ω ν : ℝ)
    (s : FastSlot m) : AnalyticOnNhd ℂ (fastSlotFactor g Y ω ν s) Y.ordinaryDomain := by
  have hbackground (l : Fin m) :
      AnalyticOnNhd ℂ (fun w : ComplexSpace n => E.background w l) Y.ordinaryDomain := by
    apply (E.background_analytic l).mono
    intro w hw
    change w ∈ Y.ordinaryDomain at hw
    exact hw.1.1.1
  have hclock (c : Fin 2) :
      AnalyticOnNhd ℂ (Y.clock c).value Y.ordinaryDomain := by
    apply (Y.clock c).analytic.mono
    intro w hw
    change w ∈ Y.ordinaryDomain at hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hw
    fin_cases c <;> aesop
  have hbackgroundNeg (l : Fin m) :
      AnalyticOnNhd ℂ (fun w : ComplexSpace n => -E.background w l) Y.ordinaryDomain := by
    exact (hbackground l).neg
  have hclockExp (c : Fin 2) (q : ℂ) :
      AnalyticOnNhd ℂ (fun w : ComplexSpace n => Complex.exp (q * (Y.clock c).value w))
        Y.ordinaryDomain := by
    exact (analyticOnNhd_const.mul (hclock c)).cexp
  have hbackgroundSubClock (l : Fin m) (c : Fin 2) :
      AnalyticOnNhd ℂ
        (fun w : ComplexSpace n => E.background w l - (ω : ℂ) * (Y.clock c).value w)
        Y.ordinaryDomain := by
    exact (hbackground l).sub (analyticOnNhd_const.mul (hclock c))
  have hbackgroundSubBackground (l l' : Fin m) :
      AnalyticOnNhd ℂ (fun w : ComplexSpace n => E.background w l - E.background w l')
        Y.ordinaryDomain := by
    exact (hbackground l).sub (hbackground l')
  cases s with
  | charge =>
      simpa [fastSlotFactor] using hclockExp d (-(fastChargeWeight ν : ℂ))
  | shift =>
      simpa [fastSlotFactor] using hclockExp (otherMixedClock d) (-(ω : ℂ))
  | shiftNode l =>
      simpa [fastSlotFactor] using
        (analyticOnNhd_const.mul (hbackgroundSubClock l (otherMixedClock d)).cexp)
  | shiftOrdinary =>
      simpa [fastSlotFactor] using
        ((hclock (otherMixedClock d)).mul (hclockExp (otherMixedClock d) (-(ω : ℂ))))
  | inverse =>
      simpa [fastSlotFactor] using (hbackgroundNeg g.ratioNode).cexp
  | thetaNode c l =>
      simpa [fastSlotFactor] using (hbackgroundSubBackground l (g.leadingNode c)).cexp
  | thetaOrdinary c =>
      simpa [fastSlotFactor] using (hclock c).mul (hbackgroundNeg (g.leadingNode c)).cexp
  | leadInverse c =>
      simpa [fastSlotFactor] using (hbackgroundNeg (g.leadingNode c)).cexp

end Hilbert16.MixedLayers
