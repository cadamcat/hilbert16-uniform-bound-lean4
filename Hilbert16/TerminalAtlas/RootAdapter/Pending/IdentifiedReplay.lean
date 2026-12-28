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
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.Tools.PassivePrimitiveReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # The replay of an identified primitive

A primitive jet which is identified with another one copies its atlas and
its plans. The first primitive is replayed on the refined chart and the
agreement of the two jets is read through the projection.
Source: `10-terminal.tex:1031–1043`, `04-calculus.tex:95–122,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets

open private reidEvToOld from Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {K0 K1 : ScalarKernel a} {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}

/-- The copied plans have the same identity transitions.
Source: `04-calculus.tex:95–122,1133–1136`, `10-terminal.tex:1031–1043`. -/
theorem PlanSeams.reidentify {m₀ : ℕ} {node : Fin m₀ ↪o Fin m} {A0 : PrimitiveFlagMap model0 C}
    {word0 : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension C}
    {X : ChartDispersal A0 word0 array E} (seams : PlanSeams node X) (A1 : PrimitiveFlagMap model1 C)
    (word1 : List (Fin a)) (agreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    PlanSeams node (X.reidentifyPrimitive A1 word1 agreement) := by
  let copy := X.reidentifyPrimitiveData A1 word1 agreement
  have general (W : PacketRequest m n k b) (R : PacketRequest m n k b) (same : W = (X.plan R).working)
      (J : FlagRawJet A1 word1 array E) (jet : J = X.toFlagRawJet.reidentifyPrimitive A1 word1 agreement)
      (nodes : 0 < m) (T : PacketTest F n b W) (Ev : PacketEvaluation (J.toCore nodes) T) : Unused node Ev := by
    subst same jet
    exact seams R (reidEvToOld agreement Ev)
  intro R T Ev
  exact general _ R (copy.working R) _ copy.jet _ T Ev

/-- The copied raw functions do not use the same nodes.
Source: `04-calculus.tex:95–109,1133–1136`, `10-terminal.tex:1031–1043`. -/
theorem RawSeams.reidentify {m₀ : ℕ} {node : Fin m₀ ↪o Fin m} {A0 : PrimitiveFlagMap model0 C}
    {word0 : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension C}
    {X : ChartDispersal A0 word0 array E} (seams : RawSeams node X) (A1 : PrimitiveFlagMap model1 C)
    (word1 : List (Fin a)) (agreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    RawSeams node (X.reidentifyPrimitive A1 word1 agreement) := by
  obtain ⟨O,openO,germ,families⟩ := seams
  refine ⟨O,openO,germ,fun j inserted => ?_⟩
  have atlas : (X.reidentifyPrimitive A1 word1 agreement).toFlagRawJet.toPacketAtlas = X.toFlagRawJet.toPacketAtlas :=
    congrArg (fun J : FlagRawJet A1 word1 array E => J.toPacketAtlas) (X.reidentifyPrimitiveData A1 word1 agreement).jet
  change PacketCalculus.UnusedFamily
    (X.reidentifyPrimitive A1 word1 agreement).toFlagRawJet.toPacketAtlas.coefficientFamily O j
  rw [atlas]
  exact families j inserted

/-- The replay passes to an identified primitive.
Source: `10-terminal.tex:1031–1043`, `04-calculus.tex:1107–1137`. -/
theorem PrimitiveReplay.identified {A0 : PrimitiveFlagMap model0 C} {word0 : List (Fin a)}
    (replay : PrimitiveReplay A0 word0) (A1 : PrimitiveFlagMap model1 C) (word1 : List (Fin a))
    (agreement : PrimitiveJetAgreement A0 word0 A1 word1) : PrimitiveReplay A1 word1 := by
  intro P V S free eligible D maps scales sub strict references A' arguments
  obtain ⟨A0',arguments0,_⟩ := replay_primitive_map A0 maps scales sub strict references
  obtain ⟨array',E',X',rooms,seams,raws⟩ := replay eligible maps scales sub strict references A0' arguments0
  have projected : PrimitiveJetAgreement A0' word0 A' word1 := by
    intro x hx
    rw [arguments,arguments0]
    exact agreement _ (maps hx)
  have same : (X'.reidentifyPrimitive A' word1 projected).freeDomain = X'.freeDomain :=
    (X'.reidentifyPrimitiveData A' word1 projected).freeDomain
  refine ⟨array',E',X'.reidentifyPrimitive A' word1 projected,
    ⟨.primitiveIdentification X' rooms.origin A' word1 projected,?_,?_,
      X'.reidentifyPrimitive_cohortPlanTrace A' word1 projected rooms.trace⟩,seams.reidentify A' word1 projected,
    raws.reidentify A' word1 projected⟩
  · rw [same]
    exact rooms.forward
  · rw [same]
    exact rooms.slice

#print axioms PlanSeams.reidentify
#print axioms RawSeams.reidentify
#print axioms PrimitiveReplay.identified

end Hilbert16.CleanRoom.Refinement
