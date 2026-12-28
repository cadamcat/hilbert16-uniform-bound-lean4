import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinChildBall.Core
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # The child extraction domain of a bin transition -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Use the quantitative motions and room bounds of the bin value estimate.
After moving to a ball point, set the arguments current at the parent band to zero. Their
smallness and the retained inverse slot give a small change in the retained ratio, preserving
its pole margins after a fixed shrink of the constants. The child uses the SAME stage as the
parent; at the crossing this is still the false stage. Its inverse slot is not extracted before
the retirement index. Extend the concrete false-room argument to that range and use the
true-room argument after the crossing. Choose every constant before the bin and centre vary.
Source: `08-mixed.tex:587–597,646–675,1152–1183,1299–1303`. -/
/-- On the quantitative transition ball, the next extraction at the same stage stays in its
analytic domain wherever the ball point lies in the enlarged bin.
Source: `08-mixed.tex:646–675,1152–1183,1299–1303`. -/
theorem smallPreChart_bin_child_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    let pres := fun (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) =>
      (smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν st p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν st p)
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν st p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν st p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν st p));
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 0).val < j → j < g.retirementNode.val + 1 →
      ∃ (Np : ℕ) (ρ C₀ ε₀ e₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
        ∀ (p : ℤ), ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x₀ ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j →
            complexOrdinaryPart x₀ ∈ κ.box →
            (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
            (j ≤ g.ratioNode.val → (fastPoleRatio g (fastExtension D)).Regular ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀) ∧
              poleRatioSector (smallPoleInverseRadius S ν) ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)‖ ≤ W ∧
              ∃ delta' : ℝ, 0 < delta' ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) delta' ∧
              smallDetuning ν hν j x₀ ≤ e₀ * delta') →
            (∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t → ‖(smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤ e₀) →
            (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t → ‖(smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x₀‖ ≤ W) →
            ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            x ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain (j + 1) := by
  exact smallBinChildBall_core g G I κ word

end Hilbert16.MixedLayers
