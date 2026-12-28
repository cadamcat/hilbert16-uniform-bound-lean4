import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_charge_slot {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ ν ∈ smallChargeSet S,
      ∀ (hν : 0 < ν),
        ∃ (t : Fin (smallBasePres g (fastChartData A) ν (LT.lt.le hν)).count),
          (smallBasePres g (fastChartData A) ν (LT.lt.le hν)).exponent t
              (g.leadingNode 0) =
            ν * g.leadingCoeff 0 := by
  intro ν _ hν
  let s : FastSlotIndex g := ⟨.charge, by simp [FastSlot.Valid]⟩
  refine ⟨fastSlotEquiv g s, ?_⟩
  have hlead : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have htri : F.coefficient (g.leadingNode 0) (g.leadingNode 0) = 0 :=
    F.triangular (g.leadingNode 0) (g.leadingNode 0) le_rfl
  have hcoord : smallSlotExponent g ν .charge (g.leadingNode 0) =
      fastChargeWeight ν * g.leadingCoeff 0 := by
    simp [smallSlotExponent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff,
      otherMixedClock, htri, g.leading_before 1 _ hlead]
  have hweight : fastChargeWeight ν = ν := by
    simp [fastChargeWeight, ne_of_gt hν]
  change smallSlotExponent g ν
    ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1
    (g.leadingNode 0) = _
  rw [Equiv.symm_apply_apply]
  rw [hcoord, hweight]

end Hilbert16.MixedLayers
