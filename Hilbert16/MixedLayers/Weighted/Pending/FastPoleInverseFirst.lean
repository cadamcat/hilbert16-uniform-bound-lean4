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
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Its first extraction index is exactly the last index on which bins are used. Source: `08-mixed.tex:1170–1183,1196–1203`. -/
theorem fastPreChart_pole_inverse_first {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      flagFirstIndex
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
            (fastPoleRatio g (fastExtension D)).inverseSlot) =
        g.retirementNode.val + 1 - 1 := by
  intro ν hν
  have hex : ∃ l : ℕ, ∃ hl : l < m, (F.coefficient g.ratioNode) ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find hex = g.retirementNode.val := by
    rw [Nat.find_eq_iff hex]
    refine ⟨⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩, ?_⟩
    intro l hl h
    obtain ⟨hlm, hne⟩ := h
    have hlt : (⟨l, hlm⟩ : Fin m) < g.retirementNode := by
      rw [Fin.lt_def]
      exact hl
    exact hne (g.retirement_before ⟨l, hlm⟩ hlt)
  have hfirst : flagFirstIndex (F.coefficient g.ratioNode) = Nat.find hex := by
    unfold flagFirstIndex
    rw [dif_pos hex]
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hinverseSlot :
      (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inverse := rfl
  have hslot :
      ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).val =
        FastSlot.inverse := by
    rw [hinverseSlot, Equiv.symm_apply_apply]
  have hinverse :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S : ℝ) ν
      ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).val = _
    rw [hslot]
    rfl
  rw [hinverse, hfirst, hfind]
  omega

end Hilbert16.MixedLayers
