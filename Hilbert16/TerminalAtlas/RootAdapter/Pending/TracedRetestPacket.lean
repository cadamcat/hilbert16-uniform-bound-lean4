import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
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
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveRetainedPath
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedTraceDatumReceipts
import Hilbert16.TerminalAtlas.RootAdapter.Pending.TracedRetestPacketCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # The recorded packet of a primitive retest

The numerical replies complete the forward laws of the packet at its
selected continuation. They keep its finite plans, its histories and its
core, so the raw identities and the identities on the plans hold on the
same chart packet.
Source: `04-calculus.tex:95–122,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {a m m₀ n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)} {X : ChartDispersal A word array E}

set_option maxHeartbeats 800000 in
/-- The selected refined chart packet itself carries the forward receipts
and the identity transitions of its primitive retest. Its core is the
selected restriction of the dispersal, with the same raw identities. -/
theorem ChartFrameCohortPlanTrace.retestPacket (origin : ConcreteChartDispersalOrigin X)
    {Q : ChartFramePacket A word E' V} (trace : ChartFrameCohortPlanTrace X Q) (node : Fin m₀ ↪o Fin m)
    (unused : ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused node Ev)
    {O : Set (ComplexSpace n)} (raw : RawUnused node X.core.coefficientFamily O) :
    ∃ U : ChartFramePacket A word E' V, U.core = Q.core ∧ UniformDatumOn U.data ∧ RetestSelection node U.data.regime U.data ∧
      RawUnused node U.core.coefficientFamily O ∧
      (∀ sign α, let g := U.core.raw sign α
        ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
          g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r) ∧
      (DispersalLeaf X → ChartPlans U ∧ PlannedChartBounds U) := by
  obtain ⟨R, retained, _, _, ⟨path⟩⟩ := trace.exists_path_on_same_room origin
  let numerical := selectedTrace_numericalReplies_of_derivativeTaylor retained
  obtain ⟨U, same, uniform, selected, raw, copies, bounds⟩ :=
    retained.numericalRetestPacket origin node unused numerical
      (retained.numericalDatum numerical path) raw
  exact ⟨U, same.trans (retained.core_unique trace), uniform, selected, raw, copies, bounds⟩

#print axioms ChartFrameCohortPlanTrace.retestPacket

end Hilbert16.RawPackets
