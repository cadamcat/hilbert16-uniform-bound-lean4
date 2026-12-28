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
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledGraphSlots
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedSlots
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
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
/-! # The prepared answers on the graph of a regular square

The head has a recorded history with the order of the comparison
sheet. Keep the entering prefixes of the active items for all later
selections. The recorded list on the graph uses those same answers.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:197–241,663–694,795–869,927–953,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

def MeasuredGraph (choice : PreparedSquareSheetSelection (S := S) V weight)
    (raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ (C : PacketCore choice.sheets.graph.Lift F n b) (head : ServedChart C) (Y : Fin v → FrameAtom C)
    (g : Fin v → PacketRequest m n k b → ℝ) (shape : ∀ i R Q, R.SameGrowthShape Q → g i R = g i Q)
    (D : PreparedListAnswerData head Y g) (change : Series.SameFrame C (Y 0).core)
    (inside : ∀ i, (Y i).core.realDomain ⊆ (Y 0).core.realDomain)
    (base : NativeHead (D.sameFrame change) shape inside),
      base.context.coherenceOrder = 7 ∧ D.ShortWindows ∧ D.MeasuredFirst ∧ D.EntryContinuations ∧
      SourcedGraphSlots choice raw

theorem MeasuredGraph.recorded (solved : MeasuredGraph choice raw) : RecordedGraphSlots choice raw := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sourced⟩ := solved
  exact sourced.recorded

#print axioms MeasuredGraph.recorded

section Slots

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
theorem MeasuredGraph.of_measured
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
    (operands : DerivativeRule.PreparedOperands ((members).atom lists 0).core)
    (level : served.order = 7) : MeasuredGraph choice raw := by
  obtain ⟨base, orderEq⟩ := nativeHead_atCut (choice := choice) (raw := raw) cut frame contains clean positive
    tag direction served old read equations carried chart marks lists fixed shape D first serve evolution
  let change := (members).sameFrame lists Subset.rfl
  refine ⟨_, headChart, (members).atom lists, growth, shape, D.allActive, change,
    fun _ => Subset.rfl, base, orderEq.trans level,
    short.guarded (fun _ a => D.On a univ), first.allActive, serve.allActive, ?_⟩
  exact SourcedGraphSlots.of_measured (choice := choice) (raw := raw) cut frame contains clean positive
    tag direction served old read equations carried chart marks lists fixed shape D short first serve
    evolution close operands

#print axioms MeasuredGraph.of_measured

end Slots

end Hilbert16.CleanRoom.Route
