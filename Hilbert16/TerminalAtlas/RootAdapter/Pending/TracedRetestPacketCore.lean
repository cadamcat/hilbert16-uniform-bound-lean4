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
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.Calculus.ShrinkChartPlans
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SeamDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedFittedPlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveAtlas
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # The recorded packet of a numerical chart reply

Installing the numerical replies of the chosen trace keeps its core,
histories and finite plans. The same trace supplies the unused identities
and the bounds on the selected ordinary room.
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
/-- The selected trace with its numerical replies supplies a retest packet
with the original coefficient family and the fitted plan estimates. -/
theorem ChartFrameCohortPlanTrace.numericalRetestPacket (origin : ConcreteChartDispersalOrigin X)
    {Q : ChartFramePacket A word E' V} (trace : ChartFrameCohortPlanTrace X Q) (node : Fin m₀ ↪o Fin m)
    (unused : ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused node Ev)
    (numerical : NumericalPlannedReplies Q.data)
    (receipts : UniformDatumOn (packetDataOfNumericalReplies Q.data numerical))
    {O : Set (ComplexSpace n)} (raw : RawUnused node X.core.coefficientFamily O) :
    ∃ U : ChartFramePacket A word E' V, U.core = Q.core ∧ UniformDatumOn U.data ∧ RetestSelection node U.data.regime U.data ∧
      RawUnused node U.core.coefficientFamily O ∧
      (∀ sign α, let g := U.core.raw sign α
        ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
          g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r) ∧
      (DispersalLeaf X → ChartPlans U ∧ PlannedChartBounds U) := by
  let U : ChartFramePacket A word E' V :=
    { Q with
      data := packetDataOfNumericalReplies Q.data numerical
      planned_keeps := plannedRepliesKeepJoins_of_numericalReplies Q.data numerical Q.planned_keeps }
  have reads : SeamReplay node U.data :=
    trace.unused_on_fitted_datum node unused U.data rfl fun h => ⟨h, rfl⟩
  refine ⟨U, rfl, receipts, reads.selection U.data.regime, ?_, trace.raw_representative_copies origin, ?_⟩
  · change RawUnused node Q.core.toPacketAtlas.coefficientFamily O
    rw [trace.atlas_eq_source]
    exact raw
  · intro leaf
    have plans := JointGrowth.ChartFrameCohortPlanTrace.chartPlans trace leaf.plans
    have bounds := JointGrowth.ChartFrameCohortPlanTrace.plannedChartBounds trace leaf.bounds
    exact ⟨(chartPlans_iff_planLaws U).mpr ((chartPlans_iff_planLaws Q).mp plans), bounds⟩

#print axioms ChartFrameCohortPlanTrace.numericalRetestPacket

end Hilbert16.RawPackets
