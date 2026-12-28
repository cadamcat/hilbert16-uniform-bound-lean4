import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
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
import Hilbert16.CleanRoom.Calculus.IndexedCutDatumInputs
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledCutInduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectHead
import Hilbert16.CleanRoom.Calculus.ScheduledDirectInputs
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCut
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Store
/-! # The native head of a measured slot on the recorded sheet

Read the actual head member on the sheet comparison chosen before
the finite demands. The common frame, the selected lists, the retained
mark and the coherence order are the same for every later trial.
Source: `04-calculus.tex:199–241,663–694,795–869,905–953,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v q : ℕ} {F : FlagSignature m k} {b : Space n}

def DirectWindowEvolution (C : PacketCore Tag F n b) : Prop :=
  ∀ {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
    {P : ScheduledScalarData V.carrier C growth} (B : DirectWindowPlan P near),
    ∃ advance : DirectWindowState.Continues P near, B.Rebases advance

theorem DirectWindowEvolution.inputs {C : PacketCore Tag F n b} (evolution : DirectWindowEvolution C)
    {V : ServedChart C} (read : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) (area : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (order : ℕ) :
    DirectWindowInputs V area growth order := by
  intro P B coherent
  obtain ⟨step, move⟩ := evolution B
  exact ⟨step, move, B.inputs step move order coherent read main backgrounds⟩

variable {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  (cut : PacketRestriction S.context (raw 0).core)
  (frame : ∀ i, FrameOf (raw 0).core (raw i).core)
  (contains : ∀ i, (raw 0).core.realDomain ⊆ (raw i).core.realDomain)
  (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive)
  (tag : choice.sheets.graph.Lift) (direction : Fin (n + k))
  (served : ServedChart choice.sheets.wideChartCore)

local notation "solved" => frameCutMembers_of_occurrences choice.sheets cut frame contains clean positive tag direction
local notation "members" => SolvedMembers.withOperandRoot solved true
local notation "headChart" => frameCutHeadServedChart_of_occurrences choice.sheets cut frame contains
    clean positive tag direction (fun _ => ItemDomainLists.empty) served

set_option maxHeartbeats 3700000 in
theorem nativeHead_atCut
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
    (first : D.MeasuredFirst) (serve : D.EntryContinuations)
    (evolution : DirectWindowEvolution ((members).atom lists 0).core) :
    let change := (members).sameFrame lists Subset.rfl
    ∃ base : NativeHead (D.allActive.sameFrame change) shape (fun _ => Subset.rfl),
      base.context.coherenceOrder = served.order := by
  intro change
  obtain ⟨reads, main, backgrounds, coherent⟩ :=
    frameCutNativeDatumGeometry_of_occurrences choice.sheets cut frame contains old read equations carried
      clean positive tag direction lists served chart marks served.order
  obtain ⟨_, _, regime, _⟩ := regimeAt_erased S.contextData.regime ((members).atom lists 0).core
    ((frameCutRoom_spec choice.sheets cut).2.2.2.2.2 S.contextData.regime)
  exact nativeHead_from_direct first serve shape 0 change (fun _ => Subset.rfl) fixed regime
    served.order (coherent 0)
    (evolution.inputs (V := change.chart headChart) (reads 0) (main 0) (backgrounds 0) area (growth 0) served.order)

#print axioms DirectWindowEvolution.inputs
#print axioms nativeHead_atCut

end Hilbert16.CleanRoom.Route
