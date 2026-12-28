import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
/-! # The complete atlas of the original chart dispersal

Restricting the real chart and its plan preserves the packet atlas,
including the terminal coefficient components and the raw functions.
Source: `04-calculus.tex:95–122,1107–1124`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}

/-- The selected packet keeps the coefficient and raw atlas of the original dispersal. -/
theorem ChartFrameCohortPlanTrace.atlas_eq_source
    {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}
    (trace : ChartFrameCohortPlanTrace X Q) : Q.core.toPacketAtlas = X.toFlagRawJet.toPacketAtlas := by
  exact congrArg (fun core : PacketCore (FlagLift F) F n b => core.toPacketAtlas) trace.core

#print axioms ChartFrameCohortPlanTrace.atlas_eq_source
end Hilbert16.RawPackets
