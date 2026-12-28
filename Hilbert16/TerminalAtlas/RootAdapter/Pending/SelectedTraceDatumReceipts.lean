import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedResponsePath
/-! # The uniform estimates of a selected chart trace

The numerical replies keep the chart's paths, finite plans and stored
histories. The resulting uniform datum still reads the same core.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–122,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.InversePackets.DatumEstimates

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)} {X : ChartDispersal A word array E}

/-- Two packets restricted from one dispersal to the same rooms have one core. -/
theorem ChartFrameCohortPlanTrace.core_unique {Q R : ChartFramePacket A word E' V}
    (first : ChartFrameCohortPlanTrace X Q) (second : ChartFrameCohortPlanTrace X R) : Q.core = R.core := by
  have same : first.shrink = second.shrink := by
    have free := first.free.trans second.free.symm
    revert free
    generalize first.shrink = s
    generalize second.shrink = t
    intro free
    cases s
    cases t
    cases free
    rfl
  rw [first.core, second.core, same]

/-- The selected numerical replies give a uniform datum at the original continuation. -/
theorem ChartFrameCohortPlanTrace.numericalDatum {Q : ChartFramePacket A word E' V}
    (trace : ChartFrameCohortPlanTrace X Q) (numerical : NumericalPlannedReplies Q.data)
    (path : RoomComplexPathSupply Q.core Q.data) :
    UniformDatumOn (packetDataOfNumericalReplies Q.data numerical) := by
  obtain ⟨rates, starts, rebase, growth⟩ := selectedDatum_forwardReceipts trace
  have continued : Nonempty (RoomComplexPathSupply Q.core (packetDataOfNumericalReplies Q.data numerical)) :=
    RoomComplexPathSupply.of_same_controls (D := Q.data) rfl rfl HEq.rfl rfl path
  exact ⟨continued, starts, rebase, growth,
    fullForwardData_of_numericalReplies Q.data rates numerical⟩

#print axioms ChartFrameCohortPlanTrace.core_unique
#print axioms ChartFrameCohortPlanTrace.numericalDatum

end Hilbert16.RawPackets
