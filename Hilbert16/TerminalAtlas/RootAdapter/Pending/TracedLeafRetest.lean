import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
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
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveLeafRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveRetainedPath
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedTraceDatumReceipts
import Hilbert16.TerminalAtlas.RootAdapter.Pending.TracedRetestPacketCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # The carried occurrence of a traced primitive retest

The numerical replies keep the refined chart, raw atlas and plan of the
selected trace. The passive increment is appended on that core. The
occurrence uses the original table with the refreshed datum.
Source: `04-calculus.tex:95–122,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.PacketCalculus Hilbert16.RawPackets
open Refinement JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D} {word : List (Fin a)}
  {E E₀ : FlagChartExtension D} {V : Set (Space S.freeCount)}
  {old : PacketCore (FlagLift F) F n b} {array : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit}
  {X : ChartDispersal replay word array E₀}

/-- A refined trace on the common chart supplies the occurrence of the old
coefficient table on the very core of the selected packet. -/
theorem primitiveLeafRetest_of_selected_trace
    {Q : ChartFramePacket replay word E V} (trace : ChartFrameCohortPlanTrace X Q)
    (origin : ConcreteChartDispersalOrigin X) (joint : ListedJoint)
    (record : Recorded Q.core (fun _ : Fin 1 => Q.core))
    (w : PrimitiveOccurrence model input word)
    (oldReal : w.Realizes old)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (tableArray : Q.core.tree.array =
      w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word)
    (seams : ∀ (R : PacketRequest S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit)
      {T : PacketTest S.signature S.ordinaryCount S.flag.ordinaryLimit (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused S.oldNode Ev)
    {ρ : ℝ} (raw : RawUnused S.oldNode X.core.coefficientFamily
      (Metric.ball (complexify S.flag.ordinaryLimit) ρ)) :
    ∃ U : ChartFramePacket replay word E V, U.core = Q.core ∧
      let w' := PrimitiveOccurrence.full w.table U
      rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) (fun _ _ => none)
        (.primitive model input word) old w Q.core ⟨.primitive model replay word, w'⟩ ∧
      Terminal S old.toPacketAtlas Q.core.toPacketAtlas ∧ w'.Realizes Q.core ∧
      RawUnused S.oldNode Q.core.coefficientFamily (Metric.ball (complexify S.flag.ordinaryLimit) ρ) := by
  obtain ⟨R, retained, _, _, ⟨path⟩⟩ := trace.exists_path_on_same_room origin
  let numerical := selectedTrace_numericalReplies_of_derivativeTaylor retained
  obtain ⟨U, same, uniform, selected, rawU, _, _⟩ :=
    retained.numericalRetestPacket origin S.oldNode seams numerical (retained.numericalDatum numerical path) raw
  have core : U.core = Q.core := same.trans (retained.core_unique trace)
  refine ⟨U, core, ?_⟩
  rw [← core] at record tableArray ⊢
  exact primitiveLeafRetest_of_chart_packet joint U record w oldReal eligible maps scales sub strict
    references arguments tableArray ⟨uniform, selected⟩ rawU

#print axioms primitiveLeafRetest_of_selected_trace

end Hilbert16.CleanRoom.Joint
