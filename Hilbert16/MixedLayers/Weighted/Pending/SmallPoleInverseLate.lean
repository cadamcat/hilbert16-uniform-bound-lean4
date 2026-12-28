import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The inverse-ratio argument is retained through the ratio transition. Source: `08-mixed.tex:1170–1179`. -/
theorem smallPreChart_pole_inverse_late {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      g.ratioNode.val <
        flagFirstIndex
          ((smallBasePres g (fastChartData A) ν hν).exponent
            (fastPoleRatio g (fastExtension D)).inverseSlot) := by
  intro ν hν
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot =
      fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩ := rfl
  have hexp :
      (smallBasePres g (fastChartData A) ν hν).exponent
          (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν
      ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 = _
    have hinvIndex :
        ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 = FastSlot.inverse := by
      rw [hinv]
      exact congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply ⟨FastSlot.inverse, trivial⟩)
    rw [hinvIndex]
    rfl
  rw [hexp]
  let hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfirst : flagFirstIndex (F.coefficient g.ratioNode) = Nat.find hex := by
    unfold flagFirstIndex
    simp only [dif_pos hex]
  have hfind : g.ratioNode.val < Nat.find hex := by
    have hratio : g.ratioNode.val < g.retirementNode.val := by
      exact Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement
    apply lt_of_lt_of_le hratio
    apply Nat.le_of_not_gt
    intro hlt
    rcases Nat.find_spec hex with ⟨hfindm, hnonzero⟩
    have hbefore : (⟨Nat.find hex, hfindm⟩ : Fin m) < g.retirementNode :=
      Fin.lt_iff_val_lt_val.mpr (by omega)
    have hzero := g.retirement_before ⟨Nat.find hex, hfindm⟩ hbefore
    exact hnonzero hzero
  rw [hfirst]
  exact hfind

end Hilbert16.MixedLayers
