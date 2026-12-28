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

private theorem mixedOutputJet_zero (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext p
      simp only [mixedOutputJet]
      rw [ih]
      simp

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_value_zero {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ),
      ν ∉ smallChargeSet S →
        ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν s p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν s p)
              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν s p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν s p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν s p))).value =
          0 := by
  intro ν hν s p hνnot
  change (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν s p) = 0
  funext y
  unfold smallValue
  have hshift :
      smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p y = fun _ => (0 : ℂ) := by
    funext v
    simp [smallValueShift, smallBaseValueAt, hνnot]
  rw [hshift, mixedOutputJet_zero]
  rfl

end Hilbert16.MixedLayers
