import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Tools.PassivePrimitiveReplay
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
/-! # The replay of an identified primitive

A primitive jet which is identified with another one copies its atlas and
its plans. The first primitive is replayed on the refined chart and the
agreement of the two jets is read through the projection.
Source: `10-terminal.tex:1031–1043`, `04-calculus.tex:95–122,1107–1137`. -/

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

end Hilbert16.CleanRoom.Refinement
