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
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPower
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
/-! # The same central slots at every smaller power

The old initial and later selections work at smaller powers on the
same fitted rooms. Build the histories at the power in use while
keeping the comparison order and the full list of occurrences fixed.
Source: `04-calculus.tex:197–241,663–694,795–869,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v q : ℕ} {F : FlagSignature m k} {b : Space n}

namespace JointGrowth.ReserveDraft.PreparedListAnswerData

variable {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g} {p : ℝ}

theorem MeasuredFirst.atPower (h : D.MeasuredFirst) (low : 2 < p) (high : p ≤ V.power) :
    (D.atPower low high).MeasuredFirst := by
  intro R
  obtain ⟨cls, r, pos, select⟩ := h R
  refine ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
    cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩, r, pos, ?_⟩
  intro Q same under
  obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := select Q same under
  exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun h => (floor h).atPower low high⟩

theorem EntryContinuations.atPower (h : D.EntryContinuations) (low : 2 < p) (high : p ≤ V.power) :
    (D.atPower low high).EntryContinuations := by
  intro a part some on R₀ T
  obtain ⟨bound, r, pos, select⟩ := h a part some on R₀ T
  refine ⟨bound, r, pos, ?_⟩
  intro R joins items jet taylor advance held entry
  obtain ⟨next, selected, floor, bounded⟩ := select R joins items jet taylor advance held entry
  exact ⟨next, selected, floor.atPower low high, bounded⟩

#print axioms MeasuredFirst.atPower
#print axioms EntryContinuations.atPower

end JointGrowth.ReserveDraft.PreparedListAnswerData

namespace Route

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

local notation "slot" => frameCutServedChartOfWide_of_occurrences choice.sheets cut frame contains
    clean positive tag direction

set_option maxHeartbeats 5900000 in
theorem sourcedAtPowers_atCut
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
    (operands : DerivativeRule.PreparedOperands ((members).atom lists 0).core) :
    let change := (members).sameFrame lists Subset.rfl
    SourcedAtPowers (slot lists served) served.order (fun i => change.atom ((members).atom lists i)) := by
  intro change
  have full : D.allActive.UniformFloors := ⟨first.allActive, serve.allActive⟩
  have shortAll : D.allActive.ShortWindows := short.guarded (fun _ a => D.On a univ)
  refine ⟨⟨area, fixed⟩, fun p low high => ?_⟩
  let next := served.atPower p low high
  have rooms := fixed.atPower low high
  obtain ⟨base, level⟩ := nativeHead_atCut (choice := choice) (raw := raw) cut frame contains clean positive
    tag direction next old read equations carried chart marks lists rooms shape (D.atPower low high)
    (first.atPower low high) (serve.atPower low high) evolution
  have output := sourcedChart_solved (raw := raw) (oldChart := V) choice.sheets cut frame contains
    clean positive tag direction lists next old read equations carried chart marks
    (area := fun _ => area) (LaterWordsDraft.PreparedRoomServices.of_fixed rooms.service) rooms.windows shape
    (D.allActive.atPower low high) (shortAll.atPower low high) (full.atPower low high) base close operands
  rw [level] at output
  exact ⟨_, output⟩

#print axioms sourcedAtPowers_atCut

end Route
end Hilbert16.CleanRoom
