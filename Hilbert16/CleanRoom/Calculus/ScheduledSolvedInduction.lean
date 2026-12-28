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
import Hilbert16.CleanRoom.Calculus.IndexedCutDatumInputs
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGraphSlots
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFrame
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The chart induction on the head of a solved list

The new head carries the earlier marked paths for the solved
member estimates. Use its actual coherence order for the whole
list. The geometric readings come from the selected sheet graph,
also at an untrimmed member of the raw evaluation.
Source: `04-calculus.tex:197–241,663–694,905–953,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ}

/-- The native continuation data used to start the induction at the
chosen head, with the original answers of every occurrence. -/
structure NativeHead (D : PreparedListAnswerData V Y g)
    (shape : ∀ i P Q, P.SameGrowthShape Q → g i P = g i Q)
    (inside : ∀ i, (Y i).core.realDomain ⊆ C.realDomain) where
  context : PacketData C
  frame : context.carrier = V.carrier
  receipts : DatumReceipts context
  retained : RetainedContinuation context V.mark
  rate : context.uniform_forward_anchors.rateConstant = 2
  classes : ScheduledPlanClasses context
  inputs : ∃ U : RoomComplexPathSupply C context,
    MarkedSamples V.mark U.rooms U.evaluations U.ready ∧ ScheduledHalfInputs U
  sources : ∀ e, D.LocalSources shape e (inside e)
  joinless : ∀ e, (D.memberScalar shape inside e).JoinlessSources context

section Square

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  (H : SheetGraph square limit weight) (cut : PacketRestriction S.context (raw 0).core)
  (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
  (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
  (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
  (served : ServedChart H.wideChartCore)

local notation "members" => SolvedMembers.withOperandRoot
  (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction) true
local notation "first" => SolvedMembers.sameFrame members lists Subset.rfl
local notation "atoms" => (fun e => SameFrame.atom first (SolvedMembers.atom members lists e))
local notation "slot" => frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive
  tag direction lists served
local notation "headChart" => frameCutHeadServedChart_of_occurrences H cut frame contains clean positive
  tag direction (fun _ => ItemDomainLists.empty) served

set_option maxHeartbeats 5500000 in
theorem sourcedChart_solved
    (old : ServedChart S.context)
    (read : ∀ e, ReadsAtMarks (old.restrict cut).carrier old.mark (raw e).core)
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j)
    {area : ℕ → Set (ComplexSpace n)} (service : LaterWordsDraft.PreparedRoomServices headChart area)
    (windows : ChartWindowService headChart)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (D : PreparedListAnswerData headChart ((members).atom lists) growth)
    (short : D.ShortWindows) (floors : D.UniformFloors)
    (base : NativeHead (D.sameFrame first) shape (fun _ => Subset.rfl))
    (close : UsesPaidContinuations ((atoms) 0).core)
    (operands : DerivativeRule.PreparedOperands ((atoms) 0).core) :
    Nonempty (ScheduledSourcedChart slot area base.context.coherenceOrder atoms) := by
  obtain ⟨reads, atLeaves, backgrounds, coherent⟩ :=
    frameCutNativeDatumGeometry_of_occurrences H cut frame contains old read equations carried clean positive
      tag direction lists served chart marks base.context.coherenceOrder
  have measured := floors.sameFrame first
  let answers := measured.schedule
  have law : ScheduledPreparedFiniteListLaw slot area base.context.coherenceOrder atoms :=
    ⟨service, windows, backgrounds 0, atLeaves, ⟨reads 0, reads⟩, coherent,
      ⟨growth, shape, answers, short.sameFrame first, measured.announces (A := answers)⟩,
      fun _ => Subset.rfl, (members).pruned lists⟩
  exact scheduledChart_of_paid close operands law (fun _ => Subset.rfl) ⟨0, rfl⟩
    base.frame rfl base.receipts base.retained base.rate base.classes base.inputs shape
    answers (short.sameFrame first) measured base.sources base.joinless

#print axioms sourcedChart_solved

end Square

end Hilbert16.CleanRoom.Route
