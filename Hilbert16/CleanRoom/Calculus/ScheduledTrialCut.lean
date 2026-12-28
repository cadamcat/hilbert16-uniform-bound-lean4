import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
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
import Hilbert16.CleanRoom.Calculus.FittedListedMemberData
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedRegularSelectedPayload
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledChartSolved
import Hilbert16.CleanRoom.Calculus.ScheduledCommonBuilder
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPrograms
import Hilbert16.CleanRoom.Calculus.ScheduledCommonSuccessor
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInput
import Hilbert16.CleanRoom.Calculus.ScheduledTrialPrices
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPower
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # The fitted inputs for an actual list on the selected graph

Use the original graph even for evaluations at a smaller power.
The old trial power lies strictly between the power of the solved
chart and that of the old cleanup. The same choice of the head
serves every finite inventory of this list.
Source: `04-calculus.tex:197–241,663–694,795–869,927–939,1068–1087`. -/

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
  {cut : PacketRestriction S.context (raw 0).core} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
  {p : ℝ} {low : 2 < p} {high : p ≤ V.power}

theorem SuccessorWindows.powers (W : SuccessorWindows choice) (low : 2 < p) :
    ∃ (served : ServedChart choice.sheets.wideChartCore) (t : ℝ),
      served.chart = choice.sheets.wideChartCore ∧
      served.mark = (fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j) ∧
      served.order = 7 ∧ served.power ≤ W.wide.power ∧ served.power ≤ choice.sheets.outer ∧
      served.power < t ∧ t < p ∧ ChartWindowService served ∧ ∃ N, LaterWordsDraft.PreparedRoomServices served N := by
  let t := (2 + p) / 2
  have t0 : 2 < t := by unfold t; linarith
  let r := min W.wide.power ((2 + t) / 2)
  have lower : 2 < r := lt_min W.wide.room (by linarith)
  have smaller : r ≤ W.wide.power := min_le_left _ _
  have fit : W.wide.power ≤ choice.sheets.outer := by
    rw [W.power]
    linarith [choice.sheets.outer_large, min_le_right (4 : ℝ) choice.sheets.outer]
  exact ⟨W.wide.atPower r lower smaller, t, W.chart, W.marks, W.order, smaller, smaller.trans fit, (min_le_right _ _).trans_lt (by linarith),
    by unfold t; linarith, W.forPower lower smaller⟩

set_option maxHeartbeats 6500000 in
theorem SuccessorWindows.serveCut (W : SuccessorWindows choice) (weight0 : 0 ≤ weight)
    {U : Set (ComplexSpace (n + q))} (fixed : CommonFrameRooms V U)
    (oldEquations : CommonEquationSelections S V)
    (input : ScheduledSourcedOn ((V.atPower p low high).restrict cut) near order (fun e => (raw e).core))
    (close : UsesPaidContinuations (raw 0).core) (operands : DerivativeRule.PreparedOperands (raw 0).core)
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive) :
    let geometry := input.listed.occurrenceGeometry
    let L := fun e => (geometry.1 e).atom
    HasCommonChildren ((V.atPower p low high).restrict cut) L →
    ∃ (tag : choice.sheets.graph.Lift) (direction : Fin (n + k))
      (served : ServedChart choice.sheets.wideChartCore) (t : ℝ) (tlow : 2 < t) (less : t < p),
      let X := frameCutMembers_of_occurrences choice.sheets cut geometry.1 geometry.2.1 clean positive tag direction
      let head := frameCutHeadServedChart_of_occurrences choice.sheets cut geometry.1 geometry.2.1
        clean positive tag direction (fun _ => ItemDomainLists.empty) served
      served.chart = choice.sheets.wideChartCore ∧
      served.mark = (fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j) ∧
      served.order = 7 ∧ served.power < t ∧ (∃ N, CommonFrameRooms head N) ∧
      ∃ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
        (D : PreparedListAnswerData ((V.atPower t tlow (less.le.trans high)).restrict cut) L g)
        (growth : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v) (A : TrialPrices m k v b),
        D.ShortWindows ∧ D.UniformFloors ∧
        (∀ e Q Q', Q.SameGrowthShape Q' → growth e Q = growth e Q') ∧
        (SymbolKeepsEntry (contextSymbols S) → kept.PreservesEntry k b) ∧
        CommonTrialBuilder D choice.sheets X head growth kept A := by
  intro geometry L children
  obtain ⟨H⟩ := ScheduledSourcedOn.trialInput (Y := L) input close operands
  obtain ⟨tag, direction, _⟩ := exists_centralMemberCoordinates choice.sheets
  obtain ⟨served, t, chart, marks, level, top, power, below, less, _, _⟩ := W.powers low
  let X := frameCutMembers_of_occurrences choice.sheets cut geometry.1 geometry.2.1 clean positive tag direction
  let head := frameCutHeadServedChart_of_occurrences choice.sheets cut geometry.1 geometry.2.1
    clean positive tag direction (fun _ => ItemDomainLists.empty) served
  have slot : choice.sheets.RoomSlot choice.sheets.wideSheetRoom served.chart := by
    rw [chart]
    exact choice.sheets.wideChartCore_roomSlot
  obtain ⟨y, hy⟩ := ((frameCutRoom_spec choice.sheets cut).2.2.2.2.2 S.contextData.regime).exists
  have inhabited (e : Fin v) : (raw e).core.realDomain.Nonempty :=
    ⟨_, geometry.2.1 e ((frameCutRoom_spec choice.sheets cut).2.2.2.1 _ hy)⟩
  obtain ⟨idx, ctx, room, atlas, context⟩ := exists_listedMemberOperands equations carried inhabited
  have frame := choice.sheets.commonSuccessor weight0 fixed oldEquations choice.mark choice.power choice.order
    head chart marks level (top.trans W.power.le)
  obtain ⟨growth, kept, A, shape, entries, build⟩ :=
    commonTrialBuilder (choice := choice) (V' := head) weight0 fixed oldEquations children H X idx ctx
      atlas room context slot marks power below less
  have tlow := served.room.trans below
  exact ⟨tag, direction, served, t, tlow, less, chart, marks, level, below, frame,
    H.growth, H.answers.atPower tlow less.le, growth, kept, A, H.short.atPower tlow less.le,
    H.floors.atPower tlow less.le, shape, entries, build⟩

#print axioms SuccessorWindows.powers
#print axioms SuccessorWindows.serveCut

end Hilbert16.CleanRoom.Route
