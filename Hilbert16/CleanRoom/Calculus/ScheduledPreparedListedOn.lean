import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncementTransport
/-! # Scheduled prepared lists on a selected chart -/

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

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

end Hilbert16.CleanRoom.JointGrowth
