import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledReachedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.RouteLedger
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredPreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredTerminalRegime
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativePreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRecipeCertificate
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRetest
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSourceSelection
/-! # The prepared scalar and its scheduled retests on the selected tail -/

set_option autoImplicit false
open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Route Hilbert16.CleanRoom.Refinement
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

section Scalar

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The initial datum and its marked read are measured on the very
list that supplies the scalar record. -/
def ScalarChartInduction (C : PacketCore Tag F n b) : Prop :=
  ∃ (V : ServedChart C) (order : ℕ),
    SourcedAtPowers V order (fun _ : Fin 1 => FrameAtom.context C)

theorem scalarChartInduction_of_measured {C : PacketCore Tag F n b}
    (measured : MeasuredLibrary C (fun _ : Fin 1 => FrameAtom.context C)) (positive : C.tree.array.IsPositive) :
    ScalarChartInduction C := by
  obtain ⟨V, near, order, law⟩ := measured
  exact ⟨V, order, law.sourcedAtPowers positive⟩

theorem ScalarChartInduction.recorded {C : PacketCore Tag F n b} (h : ScalarChartInduction C) :
    ScheduledPreparedRecorded C (fun _ : Fin 1 => C) := by
  obtain ⟨_, _, powers⟩ := h
  obtain ⟨_, ⟨chart⟩⟩ := powers.full
  exact chart.recorded (fun _ : Fin 1 => 0) powers.common

end Scalar

section Start

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)}

/-- Both kinds of initial chart carry the same induction data. -/
def PreparedTerminalStart.initialCharts (start : PreparedTerminalStart G sequence) : Prop :=
  let root := start.root
  ScalarChartInduction root.field.core ∧
    ∀ (S : FlagSaturation (packetOrdinaryFlag root.field.core root.anchors))
      (free : Fin _ ↪o Fin S.freeCount), root.field.Positive → FloorPlan.eligible S free →
      ∃ test : Joint.PreparedTested (P := root.field) (A := root.anchors)
        root.recipe.frame.1 root.recipe.expression S free, ScalarChartInduction test.field.core

theorem PreparedTerminalStart.initialCharts.records {start : PreparedTerminalStart G sequence}
    (charts : start.initialCharts) : ScheduledRootRecords start.root.recipe := by
  refine ⟨charts.1.recorded, fun S free positive eligible => ?_⟩
  obtain ⟨test, h⟩ := charts.2 S free positive eligible
  exact ⟨test, h.recorded⟩

end Start

/-- On each divergent sequence select a single prepared root together
with the actual finite classes of its scalar and its tested recipes.
The two records at a retest belong to the same selected packet.
Source: `04-calculus.tex:95–127,223–241,662–673,1107–1144`;
`11-counting.tex:838–930`. -/
theorem exists_terminalStart_withInitialCharts {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (zero : ∀ q, sequence q ∈ G.zeros)
    (divergent : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ start : PreparedTerminalStart G sequence, start.initialCharts := by
  obtain ⟨graph, raw, constructed, root⟩ :=
    terminalRegime_hasMeasuredNativeStart E G sequence zero divergent
  obtain ⟨X, B, recipe, uniform, tested, positive, record, prepared, measured, retests,
    room, value, scale, offset, hit⟩ := root
  refine ⟨⟨graph, raw, constructed,
    ⟨X, B, recipe, uniform, tested, positive, record, prepared, room, value, scale, offset, hit⟩⟩,
    scalarChartInduction_of_measured measured positive, ?_⟩
  intro Sat free pos eligible
  obtain ⟨test, law⟩ := retests Sat free pos eligible
  exact ⟨test, scalarChartInduction_of_measured law test.positive⟩

theorem exists_scheduledTerminalStart {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (zero : ∀ q, sequence q ∈ G.zeros)
    (divergent : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ start : PreparedTerminalStart G sequence, ScheduledRootRecords start.root.recipe := by
  obtain ⟨start, charts⟩ := exists_terminalStart_withInitialCharts E G sequence zero divergent
  exact ⟨start, charts.records⟩

/-- The measured extensions apply to the retained singleton at the
chosen terminal root and every eligible rebuild of the same recipe.
Source: `04-calculus.tex:184–241,1089–1144`, `11-counting.tex:838–930`. -/
theorem preparedTerminalCalculus_of_measuredExtensions (steps : MeasuredExtensions) :
    PreparedTerminalCalculus := by
  intro a n m extra S E G sequence zero divergent
  obtain ⟨start, roots⟩ := exists_scheduledTerminalStart E G sequence zero divergent
  exact ⟨start, calculus_of_measured start.root.uniform roots steps⟩

#print axioms preparedTerminalCalculus_of_measuredExtensions
#print axioms exists_terminalStart_withInitialCharts

#print axioms exists_scheduledTerminalStart

end Hilbert16.FramePolynomial
