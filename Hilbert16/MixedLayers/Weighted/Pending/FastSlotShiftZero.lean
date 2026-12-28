import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The zero shift fixes the small arguments. Source: `08-mixed.tex:1130–1135`. -/
theorem fastSlotShift_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d) (ω ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : fastSlotShift g ω ν 0 z = z := by
  funext t
  unfold fastSlotShift
  cases h : ((fastSlotEquiv g).symm t).1 <;> simp [fastClockShift]

end Hilbert16.MixedLayers
