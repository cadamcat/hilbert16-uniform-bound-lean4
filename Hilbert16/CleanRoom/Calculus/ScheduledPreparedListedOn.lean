import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncementTransport
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawRecutAllPlanCoherence
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Scheduled prepared lists on a selected chart -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {members : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b}

/-- The chart's window service, coherence and finite-word selectors serve
the same listed members. Each selected answer supplies its short columns.
Source: `04-calculus.tex:34–77,199–241,505–534,795–869`. -/
structure ScheduledPreparedFiniteListLaw (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (members : Fin v → FrameAtom C) : Prop where
  service : PreparedRoomServices V near
  windows : ChartWindowService V
  background_marks : ∀ l, TerminalMarksFree (C.backgroundAtlas l)
  marks : ∀ e, TerminalMarksFree (members e).core.toPacketAtlas
  reads : ReadsAtMarks V.carrier V.mark C ∧ ∀ e, ReadsAtMarks V.carrier V.mark (members e).core
  coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (members e).core R,
    PacketCoherence (members e).core order plan
  answered : ∃ growth : Fin v → PacketRequest m n k b → ℝ,
    (∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R) ∧
      ∃ answers : ReserveDraft.ScheduledPreparedListAnswers V members growth,
        answers.toPreparedListAnswerData.ShortWindows ∧ answers.AnnouncesControls
  inside : ∀ e, (members e).core.realDomain ⊆ C.realDomain
  zero_pruned : ∀ e, ZeroPrefixPruned (members e).core

/-- A visible list selects occurrences of one scheduled law on the current
chart. The selection may read the same occurrence more than once.
Source: `04-calculus.tex:34–77,223–241,407–432`. -/
def ScheduledPreparedListedOn (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (count : ℕ) (members : Fin count → FrameAtom C) (index : Fin s → Fin count),
    (∀ i, (members (index i)).core = X i) ∧ (∀ i, C.realDomain ⊆ (members i).core.realDomain) ∧
      ScheduledPreparedFiniteListLaw V near order members

/-- The primitive selected list supplies the scheduled law on its own
chart, with the short windows of its literal answers. -/
theorem SelectedPreparedList.scheduledLaw (S : SelectedPreparedList V near order members)
    (controls : S.scheduledAnswers.AnnouncesControls) :
    ScheduledPreparedFiniteListLaw V near order members where
  service := S.law.service
  windows := S.windows
  background_marks := S.law.background_marks
  marks := S.law.marks
  reads := S.law.reads
  coherent := S.law.coherent
  answered := ⟨S.growth, S.growth_shape, S.scheduledAnswers, ⟨S.short.fits, S.short.orders, S.short.reply⟩, controls⟩
  inside := S.law.inside
  zero_pruned := S.law.zero_pruned

/-- Selecting visible occurrences keeps their common chart and schedule. -/
theorem ScheduledPreparedListedOn.select (listed : ScheduledPreparedListedOn V near order X)
    (select : Fin t → Fin s) : ScheduledPreparedListedOn V near order (X ∘ select) := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  exact ⟨count, members, index ∘ select, fun i => same (select i), room, law⟩

/-- A product restriction preserves the schedule and restricts each
selected answer to its new ordinary room. -/
theorem ScheduledPreparedFiniteListLaw.recut (law : ScheduledPreparedFiniteListLaw V near order members)
    {ordinary : Set (Space n)} {free : Set (Space k)} (context : Inside C ordinary free)
    (inside : ∀ e, Inside (members e).core ordinary free) (nonempty : free.Nonempty) :
    ScheduledPreparedFiniteListLaw (V.recut context) near order
      (fun e => recutAtom (members e) context (inside e)) := by
  obtain ⟨growth, shape, answers, short, controls⟩ := law.answered
  exact ⟨law.service, law.windows, law.background_marks, law.marks,
    ⟨ReadsAtMarks.recut law.reads.1 context context nonempty,
      fun e => ReadsAtMarks.recut (law.reads.2 e) context (inside e) nonempty⟩,
    fun e => recutCoherence_of_allPlans (inside e) order (law.coherent e),
    ⟨growth, shape, answers.recut context inside nonempty, short.recut context inside nonempty,
      controls.recut context inside nonempty⟩,
    fun _ => subset_rfl, law.zero_pruned⟩

/-- Recut the same occurrences of the scheduled law at a smaller product. -/
theorem ScheduledPreparedListedOn.recut (listed : ScheduledPreparedListedOn V near order X)
    {ordinary : Set (Space n)} {free : Set (Space k)} (context : Inside C ordinary free)
    (inside : ∀ i, Inside (X i) ordinary free) (nonempty : free.Nonempty) :
    ScheduledPreparedListedOn (V.recut context) near order (fun i => recut (X i) ordinary free (inside i)) := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  have fits (i : Fin count) : Inside (members i).core ordinary free :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (room i)⟩
  exact ⟨count, fun i => recutAtom (members i) context (fits i), index,
    fun i => recut_congr (same i) (fits (index i)), fun _ => subset_rfl, law.recut context fits nonempty⟩

/-- At the smaller power, keep the same marks, coherence and scheduled
answers, with a room service for the new power. -/
theorem ScheduledPreparedFiniteListLaw.atPower_of_service
    (law : ScheduledPreparedFiniteListLaw V near order members)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near' : ℕ → Set (ComplexSpace n)}
    (service : PreparedRoomServices (V.atPower p low high) near') :
    ScheduledPreparedFiniteListLaw (V.atPower p low high) near' order members := by
  obtain ⟨growth, shape, answers, short, controls⟩ := law.answered
  exact ⟨service, law.windows.atPower low high, law.background_marks, law.marks,
    ⟨JointGrowth.ReadsAtMarks.atPower low high law.reads.1,
      fun e => JointGrowth.ReadsAtMarks.atPower low high (law.reads.2 e)⟩,
    law.coherent, ⟨growth, shape, answers.atPower low high, short.atPower low high, controls.atPower low high⟩,
    law.inside, law.zero_pruned⟩

/-- The visible selection serves at the smaller power on its original chart. -/
theorem ScheduledPreparedListedOn.atPower_of_service (listed : ScheduledPreparedListedOn V near order X)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near' : ℕ → Set (ComplexSpace n)}
    (service : PreparedRoomServices (V.atPower p low high) near') :
    ScheduledPreparedListedOn (V.atPower p low high) near' order X := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  exact ⟨count, members, index, same, room, law.atPower_of_service low high service⟩

/-- Rebase the scheduled law on the same frame at a core whose marks
are read on the chart and whose real room contains the members. -/
theorem ScheduledPreparedFiniteListLaw.sameFrame (law : ScheduledPreparedFiniteListLaw V near order members)
    {D : PacketCore Tag F n b} (frame : Series.SameFrame C D)
    (reads : ReadsAtMarks V.carrier V.mark D) (rooms : ∀ e, (members e).core.realDomain ⊆ D.realDomain) :
    ScheduledPreparedFiniteListLaw (frame.chart V) near order (fun e => frame.atom (members e)) := by
  obtain ⟨growth, shape, answers, short, controls⟩ := law.answered
  exact ⟨law.service, law.windows, fun l => congrFun frame.backgroundAtlas l ▸ law.background_marks l,
    law.marks, ⟨frame.readsAtMarks reads, fun e => frame.readsAtMarks (law.reads.2 e)⟩,
    law.coherent, ⟨growth, shape, answers.sameFrame frame, short.sameFrame frame, controls.sameFrame frame⟩, rooms, law.zero_pruned⟩

/-- A visible member with the same frame can itself be the chart
context. The scheduled list keeps all selected occurrences. -/
theorem ScheduledPreparedListedOn.toMemberFrame (listed : ScheduledPreparedListedOn V near order X)
    (first : Fin s) (frame : Series.SameFrame C (X first)) :
    ScheduledPreparedListedOn (frame.chart V) near order X := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  have covers : C.realDomain ⊆ (X first).realDomain := same first ▸ room (index first)
  have reads : ReadsAtMarks V.carrier V.mark (X first) := same first ▸ law.reads.2 (index first)
  exact ⟨count, fun e => frame.atom (members e), index, same, fun e => frame.realDomain.trans (room e),
    law.sameFrame frame reads (fun e => (law.inside e).trans covers)⟩

#print axioms SelectedPreparedList.scheduledLaw
#print axioms ScheduledPreparedListedOn.select
#print axioms ScheduledPreparedListedOn.recut
#print axioms ScheduledPreparedListedOn.atPower_of_service
#print axioms ScheduledPreparedListedOn.toMemberFrame

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

/-- The primitive chart's single context occurrence has a scheduled
listed law, with its datum at the marks of the same chart.
Source: `04-calculus.tex:34–77,223–241,662–673`. -/
theorem scheduledPreparedListedOn_initialChart (frame : RootFrame D K)
    (anchors : PacketRegimeWitness K) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)) (datum : PacketData K),
      ScheduledPreparedListedOn V (fun _ => near) 0 (fun _ : Fin 1 => K) ∧
        FrameDatum V datum ∧ datum.coherenceOrder = 0 := by
  obtain ⟨V, near, datum, selected, marked, order, controls, _⟩ :=
    scheduledPreparedListWithControls_initialChart frame anchors
  exact ⟨V, near, datum, ⟨1, fun _ => FrameAtom.context K, id, fun _ => rfl, fun _ => subset_rfl,
    selected.scheduledLaw controls⟩, marked, order⟩

#print axioms scheduledPreparedListedOn_initialChart

end Hilbert16.CleanRoom.JointGrowth
