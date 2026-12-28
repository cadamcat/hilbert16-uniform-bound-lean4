import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledBoundedTrial
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledGraphSlots
import Hilbert16.CleanRoom.Calculus.ScheduledHeldTrial
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The later and native obligations on the actual solved occurrences

The graph, slots, marks, sweeps and initial class are chosen together.
When the later selections and the earlier native histories are
available at that head, the same choices give the recorded slots
and the chart for subsequent formulas.
Source: `04-calculus.tex:197–241,663–694,905–953,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v q : ℕ} {F : FlagSignature m k} {b : Space n}

variable {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context (raw 0).core} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
  {p : ℝ} {low : 2 < p} {high : p ≤ V.power}

set_option maxHeartbeats 900000 in
theorem RecordedGraphSlots.of_measured
    (frame : ∀ i, FrameOf (raw 0).core (raw i).core)
    (contains : ∀ i, (raw 0).core.realDomain ⊆ (raw i).core.realDomain)
    (read : ∀ i, ReadsAtMarks ((V.atPower p low high).restrict cut).carrier V.mark (raw i).core)
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive)
    (tag : choice.sheets.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart choice.sheets.wideChartCore)
    (chart : served.chart = choice.sheets.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j)
    {area : ℕ → Set (ComplexSpace n)} :
    let X := frameCutMembers_of_occurrences choice.sheets cut frame contains clean positive tag direction
    let members := X.withOperandRoot true
    let head := frameCutHeadServedChart_of_occurrences choice.sheets cut frame contains
      clean positive tag direction (fun _ => ItemDomainLists.empty) served
    let first := members.sameFrame lists Subset.rfl
    LaterWordsDraft.PreparedRoomServices head area → ChartWindowService head →
    (∃ U, CommonFrameRooms head U) →
    ∀ {growth : Fin v → PacketRequest m n k b → ℝ}
      (shape : ∀ e Q Q', Q.SameGrowthShape Q' → growth e Q = growth e Q')
      (A : PreparedListAnswerData head (members.atom lists) growth),
      A.ShortWindows → A.UniformFloors →
      NativeHead (A.sameFrame first) shape (fun _ => Subset.rfl) →
      UsesPaidContinuations (members.atom lists 0).core →
      DerivativeRule.PreparedOperands (members.atom lists 0).core →
      RecordedGraphSlots choice raw := by
  intro X members head first service windows common growth shape A short floors base close operands
  obtain ⟨out⟩ := sourcedChart_solved (raw := raw) (oldChart := V) choice.sheets cut frame contains
    clean positive tag direction lists served (V.atPower p low high) read equations carried
    chart marks service windows shape A short floors base close operands
  exact RecordedGraphSlots.of_cut (choice := choice) (raw := raw) cut frame contains clean positive
    tag direction lists served (out.recorded id common)

#print axioms RecordedGraphSlots.of_measured

end Hilbert16.CleanRoom.Route
