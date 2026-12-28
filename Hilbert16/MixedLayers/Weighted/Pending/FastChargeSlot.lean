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
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_charge_slot {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ ν ∈ fastChargeSet,
      ∀ (hν : 0 < ν),
        ∃ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν (LT.lt.le hν)).count),
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν (LT.lt.le hν)).exponent t
              (g.leadingNode 1) =
            ν * g.leadingCoeff 1 := by
  intro ν hνS hν
  let s : FastSlotIndex g := ⟨FastSlot.charge, trivial⟩
  refine ⟨fastSlotEquiv g s, ?_⟩
  have hν0 : ν ≠ 0 := ne_of_gt hν
  change fastSlotExponent g (fastOmega S) ν
    ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1 (g.leadingNode 1) = _
  rw [Equiv.symm_apply_apply]
  simp [s, fastSlotExponent, fastChargeWeight, hν0,
    MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff]

end Hilbert16.MixedLayers
