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
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Its first extraction index is exactly the last index on which bins are used. Source: `08-mixed.tex:1170–1183,1196–1203`. -/
theorem smallPreChart_pole_inverse_first {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      flagFirstIndex
          ((smallBasePres g (fastChartData A) ν hν).exponent
            (fastPoleRatio g (fastExtension D)).inverseSlot) =
        g.retirementNode.val + 1 - 1 := by
  intro ν hν
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfirst : flagFirstIndex (F.coefficient g.ratioNode) = g.retirementNode.val := by
    rw [flagFirstIndex, dif_pos hex, Nat.find_eq_iff hex]
    constructor
    · exact ⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
    · intro l hl
      rintro ⟨hlm, hne⟩
      have hzero : F.coefficient g.ratioNode ⟨l, hlm⟩ = 0 :=
        g.retirement_before ⟨l, hlm⟩ (Fin.mk_lt_mk.mpr hl)
      exact hne hzero
  have hexp :
      (smallBasePres g (fastChartData A) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    have hvalid : FastSlot.Valid g FastSlot.inverse := by trivial
    let inv : FastSlotIndex g := ⟨FastSlot.inverse, hvalid⟩
    have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := by
      rfl
    have hslot :
        ((fastSlotEquiv g).symm
          (fastPoleRatio g (fastExtension D)).inverseSlot).1 = FastSlot.inverse := by
      rw [hinv, Equiv.symm_apply_apply]
    change smallSlotExponent g ν
      (((fastSlotEquiv g).symm
        (fastPoleRatio g (fastExtension D)).inverseSlot).1) = F.coefficient g.ratioNode
    rw [hslot]
    simp [smallSlotExponent, fastSlotExponent]
  rw [hexp, hfirst]
  omega

end Hilbert16.MixedLayers
