import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.ClearedFitLeafComponents
import Hilbert16.FramePolynomial.Pending.ConcreteFixedRoomKeeps
import Hilbert16.FramePolynomial.Pending.FittedDispersalRealDomain
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
/-! # Concrete plans on fitted ordinary rooms

Source: 03-separation.tex:91–112; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {X : ChartDispersal A word array E}

/-- A retained chart shrink and the actual cleared coefficient fit suffice
to keep the fitted input room in the same original concrete plan. Explicit
ordinary requirements are not asserted by the cleared fit. -/
theorem frameConcreteFittedPlan_keeps
    {U : Set (ComplexSpace n)} (fixed : ConcreteChartDispersalFixedRoom X U)
    (S : X.toFlagRawJet.ChartShrink E') (R : PacketRequest m n k b)
    (hU : (E'.fitChartRequest R).ordinary.larger ⊆ U)
    (hfit : OrdinaryRoomFits X.core
      (PacketRequest.empty (E'.fitChartRequest R).ordinary)
      { (X.plan (E'.fitChartRequest R)).working with ordinaryDomainRequirements := [] }) :
    (X.plan (E'.fitChartRequest R)).working.ordinary = (E'.fitChartRequest R).ordinary := by
  apply frameConcreteFixedRoom_plan_keeps fixed (E'.fitChartRequest R) hU
  · exact frameClearedOrdinaryFit_leafComponents X.core _ _ U hU hfit
  · exact frameFittedDispersalRequest_realDomain X S R

end Hilbert16.FramePolynomial
