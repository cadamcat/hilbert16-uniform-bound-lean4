import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_finalBin_snoc {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (j : ℕ) (α : Space j) (c : ℝ),
      g.retirementNode.val + 1 ≤ j →
        fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) (Fin.snoc α c) =
          fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α := by
  intro j α c hj
  have hlast : ¬ j < g.retirementNode.val + 1 := by omega
  have hsum :
      (∑ l : Fin (j + 1),
        if l.val < g.retirementNode.val + 1 then |(Fin.snoc α c) l| else 0) =
        ∑ l : Fin j, if l.val < g.retirementNode.val + 1 then |α l| else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    simp [hlast]
  unfold fastFinalBin
  rw [hsum]

end Hilbert16.MixedLayers
