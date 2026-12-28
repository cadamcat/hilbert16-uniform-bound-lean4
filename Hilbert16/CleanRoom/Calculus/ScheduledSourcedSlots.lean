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
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPower
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledGraphSlots
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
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
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
/-! # The recorded graph with its sources at all powers

At a cut of the comparison sheet, keep the same central slots and the
same real projection. Both the unmodified stored list and evaluated
lists on narrower cuts carry a chart on their first occurrence.
Source: `04-calculus.tex:197–241,663–694,905–953,1068–1087`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.CleanRoom.Stage Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

def SourcedGraphSlots (choice : PreparedSquareSheetSelection (S := S) V weight)
    (raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ (Z : Fin v → PacketCore choice.sheets.graph.Lift F n b)
    (slot : ServedChart (Z 0)) (order : ℕ) (Y : Fin v → FrameAtom (Z 0)),
    (∀ i, (Y i).core = Z i) ∧ SourcedAtPowers slot order Y ∧ SharedFrame Z ∧
    (∀ i, PulledSlot choice.sheets.graph (raw i) (Z i)) ∧
    (∀ i, CalculatedScalar choice.sheets.graph (raw i) (Z i)) ∧
    CalculatedBackgrounds choice.sheets.graph (Z 0) ∧ WideFrame (Z 0) ∧ RoomCofinal S.context (Z 0)

theorem SourcedGraphSlots.recorded (slots : SourcedGraphSlots choice raw) : RecordedGraphSlots choice raw := by
  obtain ⟨Z, slot, order, Y, eq, sources, laws⟩ := slots
  obtain ⟨_, ⟨H⟩⟩ := sources.full
  refine ⟨Z, ?_, laws⟩
  have same : (fun i => (Y (id i)).core) = Z := funext eq
  exact (congrArg (ScheduledPreparedRecorded (Z 0)) same).mp (H.recorded id sources.common)

#print axioms SourcedGraphSlots.recorded

variable (cut : PacketRestriction S.context (raw 0).core)
  (frame : ∀ i, FrameOf (raw 0).core (raw i).core)
  (contains : ∀ i, (raw 0).core.realDomain ⊆ (raw i).core.realDomain)
  (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive)
  (tag : choice.sheets.graph.Lift) (direction : Fin (n + k))
  (served : ServedChart choice.sheets.wideChartCore)

local notation "solved" => frameCutMembers_of_occurrences choice.sheets cut frame contains clean positive tag direction
local notation "members" => SolvedMembers.withOperandRoot solved true
local notation "headChart" => frameCutHeadServedChart_of_occurrences choice.sheets cut frame contains
    clean positive tag direction (fun _ => ItemDomainLists.empty) served

set_option maxHeartbeats 2600000 in
theorem SourcedGraphSlots.of_measured
    (old : ServedChart S.context)
    (read : ∀ i, ReadsAtMarks (old.restrict cut).carrier old.mark (raw i).core)
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (chart : served.chart = choice.sheets.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j)
    (lists : Fin v → ItemDomainLists m n b) {area : Set (ComplexSpace n)}
    (fixed : CommonFrameRooms headChart area)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ i Q Q', Q.SameGrowthShape Q' → growth i Q = growth i Q')
    (D : PreparedListAnswerData headChart ((members).atom lists) growth)
    (short : D.ShortWindows) (first : D.MeasuredFirst) (serve : D.EntryContinuations)
    (evolution : DirectWindowEvolution ((members).atom lists 0).core)
    (close : UsesPaidContinuations ((members).atom lists 0).core)
    (operands : DerivativeRule.PreparedOperands ((members).atom lists 0).core) : SourcedGraphSlots choice raw := by
  obtain ⟨shared, slots, arrays, backgrounds, tail⟩ :=
    frameCutCentralSlots_of_occurrences choice.sheets cut frame contains clean positive tag direction lists
  let slot := frameCutServedChartOfWide_of_occurrences choice.sheets cut frame contains
    clean positive tag direction lists served
  have sources := sourcedAtPowers_atCut (choice := choice) (raw := raw) cut frame contains clean positive
    tag direction served old read equations carried chart marks lists fixed shape D short first serve
    evolution close operands
  exact ⟨fun i => ((members).atom lists i).core, slot, served.order, _, fun _ => rfl, sources,
    shared, slots, arrays, backgrounds, ⟨slot.toWideChart⟩, tail⟩

#print axioms SourcedGraphSlots.of_measured

end Hilbert16.CleanRoom.Route
