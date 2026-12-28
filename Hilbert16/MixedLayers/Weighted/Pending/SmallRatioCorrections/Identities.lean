import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Slots
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers.RatioCorrections

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}

/-- The small presentation has the same correction coordinates as the fixed fast presentation. -/
theorem small_correction_coord_eq (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) (j : ℕ) (x : ComplexSpace (n + k)) (t : Fin (Fintype.card (FastSlotIndex g))) :
    fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g Y ν hν).pointAt j x).1 t =
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g Y (fastOmega_pos S) 1 (by norm_num)).pointAt j x).1 t := by
  cases hs : ((fastSlotEquiv g).symm t).1 <;>
    simp [fastThetaCoeff, hs, fastBasePres, smallBasePres, FlagPresentation.pointAt,
      FlagPresentation.Early, FlagPresentation.argument, smallSlotExponent, smallSlotFactor,
      fastSlotExponent, fastSlotFactor]

end Hilbert16.MixedLayers.RatioCorrections
