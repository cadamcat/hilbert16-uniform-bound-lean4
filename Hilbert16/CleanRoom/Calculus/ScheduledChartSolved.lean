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
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncementTransport
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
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
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The common chart after a regular square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n}
  {u : Space q} {C : PacketCore Tag F (n + q) (Fin.append b u)} {V : ServedChart C}
  {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ} {X : Fin v → PacketCore Tag F (n + q) (Fin.append b u)}

/-- The selected old occurrences supply the geometry of the common
cut and the actual determinations of each input.
Source: `04-calculus.tex:90–109,223–241,905–953`. -/
theorem ScheduledPreparedListedOn.occurrenceGeometry (listed : ScheduledPreparedListedOn V near order X) :
    (∀ i, FrameOf C (X i)) ∧ (∀ i, C.realDomain ⊆ (X i).realDomain) ∧
      ∀ i, ReadsAtMarks V.carrier V.mark (X i) := by
  obtain ⟨_, members, index, same, room, law⟩ := listed
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← same i]
    exact FrameOf.ofAtom (members (index i))
  · rw [← same i]
    exact room (index i)
  · rw [← same i]
    exact law.reads.2 (index i)

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Route
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {wide : WideChart S.context} {square : WideSquare S wide} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldChart : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
  (H : SheetGraph square limit weight) (cut : PacketRestriction S.context (raw 0).core)
  (old : ScheduledPreparedListedOn (oldChart.restrict cut) near order (fun e => (raw e).core))
  (positive : ∀ i, (raw i).Positive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
  (served : ServedChart H.wideChartCore)

local notation "geometry" => old.occurrenceGeometry
local notation "members" => SolvedMembers.withOperandRoot (frameCutMembers_of_occurrences H cut geometry.1 geometry.2.1
  (fun _ => true) (fun e _ => positive e) tag direction) true
local notation "first" => SolvedMembers.sameFrame members lists Subset.rfl
local notation "atoms" => (fun e => SameFrame.atom first (SolvedMembers.atom members lists e))
local notation "slot" => frameCutServedChartOfWide_of_occurrences H cut geometry.1 geometry.2.1
  (fun _ => true) (fun e _ => positive e) tag direction lists served
local notation "headChart" => frameCutHeadServedChart_of_occurrences H cut geometry.1 geometry.2.1
  (fun _ => true) (fun e _ => positive e) tag direction (fun _ => ItemDomainLists.empty) served

/-- Clean the old positive slots before pulling them through the graph.
Their new raw trees have no negative child at a zero prefix.
Source: `04-calculus.tex:494–537,1006–1075`. -/
theorem scheduledSolved_nonnegative (e : Fin v) (sign : Bool) (j : Fin m) (a : ℝ)
    (ha : a ∈ ((atoms) e).core.tree.children sign j 0) : 0 ≤ a :=
  seriesChildren_nonneg (retainedSymbols S.context S.contextData) (rootCore (raw e).core).toPacketAtlas
    H.graph.ordinary (positive e) sign j a ha

/-- The selected solved answers and datum plans give the next chart
on the same graph as the old cut. The old list supplies the marked
determinations and the implicit series supplies nonnegative children.
Source: `04-calculus.tex:662–673,905–953,1006–1087`. -/
theorem scheduledChartInduction_of_solvedPlans
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j)
    {solvedNear : ℕ → Set (ComplexSpace n)} {coherence : ℕ}
    (service : PreparedRoomServices headChart solvedNear) (windows : ChartWindowService headChart)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers : ReserveDraft.ScheduledPreparedListAnswers headChart ((members).atom lists) growth)
    (short : answers.toPreparedListAnswerData.ShortWindows) (announced : answers.AnnouncesControls)
    (data : ∀ e, PacketData ((atoms) e).core)
    (carrier : (data 0).carrier = (slot).carrier)
    (receipts : DatumReceipts (data 0)) (continued : RetainedContinuation (data 0) (slot).mark)
    (rate : (data 0).uniform_forward_anchors.rateConstant = 2)
    (classes : ScheduledPlanClasses (data 0))
    (levels : ∀ e, (data e).coherenceOrder = coherence)
    (measured : ∀ e, (data e).uniform_forward_anchors.growthBound = growth e)
    (plans : ∀ R : PacketRequest m n k b, ∃ (a : answers.Answer) (W : PacketRequest m n k b)
      (room : OrdinaryRoom n b), answers.On a univ ∧ (∀ e, (answers.working a).member e = W) ∧
        room.smaller ⊆ W.ordinary.smaller ∧ room.larger ⊆ W.ordinary.larger ∧
        PaysFiniteRequest R W ∧ ∀ e, ((data e).plan R).working = W.withRoom room)
    (paths : ∀ e, RoomComplexPathSupply ((atoms) e).core (data e))
    (inputs : ScheduledHalfInputs (paths 0))
    (samples : ∀ e, MarkedSamples (slot).mark (paths e).rooms (paths e).evaluations (paths e).ready)
    (forward : ∀ e, ForwardContinuation (data e) (paths e)) :
    Nonempty (ScheduledChartInduction slot solvedNear coherence atoms) := by
  obtain ⟨reads, atLeaves, backgrounds, coherent⟩ :=
    frameCutNativeDatumGeometry_of_occurrences H cut geometry.1 geometry.2.1 oldChart geometry.2.2
      equations carried (fun _ => true) (fun e _ => positive e) tag direction lists served chart marks coherence
  have law : ScheduledPreparedFiniteListLaw slot solvedNear coherence atoms :=
    ⟨service, windows, backgrounds 0, atLeaves, ⟨reads 0, reads⟩, coherent,
      ⟨growth, shape, answers.sameFrame first, short.sameFrame first, announced.sameFrame first⟩,
      fun _ => Subset.rfl, (members).pruned lists⟩
  refine ⟨⟨law, fun _ => Subset.rfl, ⟨0, rfl⟩, data 0, carrier, levels 0, receipts, continued,
    rate, classes, ⟨paths 0, samples 0, inputs⟩, growth, shape, answers.sameFrame first, short.sameFrame first, announced.sameFrame first,
    data, levels, measured, plans, paths, samples, forward, fun e _ => Or.inl ?_⟩⟩
  exact fun sign j _ a ha => scheduledSolved_nonnegative H cut old positive tag direction lists e sign j a ha

#print axioms scheduledSolved_nonnegative
#print axioms scheduledChartInduction_of_solvedPlans

end Hilbert16.CleanRoom.Series
