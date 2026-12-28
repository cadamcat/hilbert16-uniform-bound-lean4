import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# Openness of the ordinary domain of stable chart data

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

/- Proof sketch. `E.domain_open.inter Y.clock.domain_open` intersected with the finite intersection `isOpen_iInter_of_finite` of `(Y.bounded j).domain_open`. -/
/-- The common ordinary domain of stable chart data is open. -/
theorem isOpen_stableChartData_ordinaryDomain (Y : StableChartData A E) : IsOpen Y.ordinaryDomain := by
  unfold StableChartData.ordinaryDomain
  exact (E.domain_open.inter Y.clock.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

end Hilbert16.OneRateLayers
