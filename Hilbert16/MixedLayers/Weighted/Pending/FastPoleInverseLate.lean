import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The inverse-ratio argument is retained through the ratio transition. Source: `08-mixed.tex:1170–1179`. -/
theorem fastPreChart_pole_inverse_late {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      g.ratioNode.val <
        flagFirstIndex
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
            (fastPoleRatio g (fastExtension D)).inverseSlot) := by
  classical
  intro ν hν
  have hexp :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
          (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    let s : FastSlotIndex g := ⟨.inverse, trivial⟩
    change fastSlotExponent g (fastOmega S) ν
      (((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) = F.coefficient g.ratioNode
    rw [(fastSlotEquiv g).symm_apply_apply s]
    rfl
  rw [hexp]
  let h : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  rw [flagFirstIndex, dif_pos h]
  by_contra hnot
  have hratio : g.ratioNode.val < g.retirementNode.val := by
    simpa only [Fin.lt_def] using g.ratio_lt_retirement
  have hfind_lt : Nat.find h < g.retirementNode.val :=
    lt_of_le_of_lt (Nat.le_of_not_gt hnot) hratio
  rcases Nat.find_spec h with ⟨hfind_bound, hfind_ne⟩
  have hzero := g.retirement_before ⟨Nat.find h, hfind_bound⟩ hfind_lt
  exact hfind_ne hzero

end Hilbert16.MixedLayers
