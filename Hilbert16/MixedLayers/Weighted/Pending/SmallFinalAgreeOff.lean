import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallAgreeOff_mixedOutputJet_zero (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext p
      simp only [mixedOutputJet]
      rw [ih]
      simp

private theorem smallAgreeOff_smallTaylorCoeff_const_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => (0 : ℂ)) y β = 0 := by
  unfold smallTaylorCoeff
  by_cases hzero : (multiIndexList β).length = 0
  · simp [hzero, iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hzero 0]
    simp

private theorem smallAgreeOff_smallValue_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (word : List (Fin a)) (ε ε' ν : ℝ)
    (p : ℤ) (hνnot : ν ∉ smallChargeSet S) :
    smallValue g (fastChartData A) word ε ε' ν true p = fun _ => 0 := by
  funext y
  unfold smallValue
  have hshift :
      smallValueShift g (fastChartData A) ε ε' ν true p y = fun _ => (0 : ℂ) := by
    funext v
    simp [smallValueShift, smallBaseValueAt, hνnot]
  rw [hshift, smallAgreeOff_mixedOutputJet_zero]

/-- Off the actual charges the far bins of a label agree with the label's final bin (both extractions vanish).
Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_final_agree_off {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν), ν ∉ smallChargeSet S → ∀ (j : ℕ) (hj : j ≤ m) (α : Space j),
      g.retirementNode.val + 1 ≤ j →
        ∀ (p : ℤ),
          fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α ≤ p →
            ∀
              x ∈
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                          p))).extractDomain
                  j,
              x ∈
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (AnalyticOnNhd.mono
                          (smallValue_analytic_wide G g I κ word ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                              α)))).extractDomain
                    j →
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            p))).extract
                    j hj α x =
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (AnalyticOnNhd.mono
                          (smallValue_analytic_wide G g I κ word ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)))).extract
                    j hj α x := by
  intro ν hν hνnot j hj α hjRet p hp x hxP hxQ
  let P : FlagPresentation (fastExtension D) :=
    (smallBasePres g (fastChartData A) ν hν).withRoomValue
      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))
  let Q : FlagPresentation (fastExtension D) :=
    (smallBasePres g (fastChartData A) ν hν).withRoomValue
      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
      (AnalyticOnNhd.mono
        (smallValue_analytic_wide G g I κ word ν true
          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)))
  have hPvalue : P.value = fun _ => (0 : ℂ) := by
    funext y
    change smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y = 0
    exact congrFun
      (smallAgreeOff_smallValue_zero g word κ.cutoff κ.gevrey ν p hνnot) y
  have hQvalue : Q.value = fun _ => (0 : ℂ) := by
    funext y
    change smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true
      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α) y = 0
    exact congrFun
      (smallAgreeOff_smallValue_zero g word κ.cutoff κ.gevrey ν
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α) hνnot) y
  have hPextract : P.extract j hj α x = 0 := by
    simp [FlagPresentation.extract, hPvalue,
      smallAgreeOff_smallTaylorCoeff_const_zero]
  have hQextract : Q.extract j hj α x = 0 := by
    simp [FlagPresentation.extract, hQvalue,
      smallAgreeOff_smallTaylorCoeff_const_zero]
  change P.extract j hj α x = Q.extract j hj α x
  rw [hPextract, hQextract]

end Hilbert16.MixedLayers
