import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_finalBin_snoc {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) :
    ∀ (j : ℕ) (α : Space j) (c : ℝ),
      g.retirementNode.val + 1 ≤ j →
        fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) (Fin.snoc α c) =
          fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α := by
  intro j α c hj
  have hsum :
      (∑ l : Fin (j + 1), if l.val ≤ g.retirementNode.val then |(Fin.snoc α c) l| else 0) =
        ∑ l : Fin j, if l.val ≤ g.retirementNode.val then |α l| else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ j ≤ g.retirementNode.val := by omega
    simp [Fin.snoc_castSucc, hlast]
  simp [fastFinalBin, hsum]

end Hilbert16.MixedLayers
