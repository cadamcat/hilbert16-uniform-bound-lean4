import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorClass
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.Separation.SuccessorFamilies
/-! # Exact preparation of terminal successors

A prepared successor fixes its reached request and anchor shift before
applying it to a family. The late members retain their histories,
comparisons, rate-only bounds, and the rooms of the preceding tests.
Source: `03-separation.tex:91–112,142–172,1335–1392`; `04-calculus.tex:46–77,245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Exact late families and their numerical receipts at prepared answers. -/
structure PreparedTerminalSuccessors (D : PacketData C) where
  Answer : Type
  request : Answer → PacketRequest m n k b
  admits : ∀ a, ControlledHistoryFamily D (request a) → Prop
  certified : ∀ a S, admits a S → D.uniform_forward_anchors.certified (request a) S
  exact : ∀ a S, admits a S → S.Exact
  growth : ∀ a S, admits a S → ∀ L, L.Refines (request a) →
    PacketLabelGrowth S.family S.evaluation L (D.uniform_forward_anchors.growthBound L) ∧
    ∀ q, PacketLabelGrowth (D.availability.state (S.history q)).family
      (D.availability.state (S.history q)).evaluation L (D.uniform_forward_anchors.growthBound L)
  tail : ∀ a S, admits a S → ∀ N : ℕ, admits a (S.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N))
  nextBeyond : ∀ a (R' : PacketRequest m n k b) (lead : ℝ), LaterRequestExtension (request a) R' →
    R'.ordinary = (request a).ordinary → OrdinaryRoomFits C (request a) R' →
    ∃ (a' : Answer) (shift : ℝ), 0 ≤ shift ∧
      (request a').backstep + lead ≤ shift ∧ R'.Refines (request a') ∧ LaterRequestExtension (request a) (request a') ∧
      OrdinaryRoomFits C (request a) (request a') ∧
      (request a').retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ (request a').collarWindowConstant ∧
      ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
      ∀ (old : ControlledHistoryFamily D (request a)), admits a old → ClockValuesAtMost old.family.threshold 0 →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (request a')),
        let idx := fun q => q + N
        let tail := old.reindexCofinal idx (tendsto_add_atTop_nat N)
        admits a' S' ∧ S'.Exact ∧ S'.StartFloor ∧ tail.Successor shift S' ∧
        ExpressionsKept old.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SelectedReplyEstimates S' ∧
        SelectedRateEstimates S' D.uniform_forward_anchors.growthBound ∧
        ClockValuesAtMost S'.family.threshold 0 ∧
        (∀ i j, (S'.family.test i).geometry.epsilon j ≤ (old.family.test (idx i)).geometry.epsilon j) ∧
        (∀ i j, j ∉ (request a).retainedJoins → (S'.family.test i).geometry.epsilon j ≤ cap j) ∧
        ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain

namespace PreparedTerminalSuccessors

variable {D : PacketData C}

/-- Serve the next request at a nonnegative advance. -/
theorem next (P : PreparedTerminalSuccessors D) : ∀ (a : P.Answer) (R' : PacketRequest m n k b), LaterRequestExtension (P.request a) R' →
    R'.ordinary = (P.request a).ordinary → OrdinaryRoomFits C (P.request a) R' →
    ∃ (a' : P.Answer) (shift : ℝ), 0 ≤ shift ∧
      R'.Refines (P.request a') ∧ LaterRequestExtension (P.request a) (P.request a') ∧
      OrdinaryRoomFits C (P.request a) (P.request a') ∧
      (P.request a').retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ (P.request a').collarWindowConstant ∧
      ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
      ∀ (old : ControlledHistoryFamily D (P.request a)), P.admits a old → ClockValuesAtMost old.family.threshold 0 →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (P.request a')),
        let idx := fun q => q + N
        let tail := old.reindexCofinal idx (tendsto_add_atTop_nat N)
        P.admits a' S' ∧ S'.Exact ∧ S'.StartFloor ∧ tail.Successor shift S' ∧
        ExpressionsKept old.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SelectedReplyEstimates S' ∧
        SelectedRateEstimates S' D.uniform_forward_anchors.growthBound ∧
        ClockValuesAtMost S'.family.threshold 0 ∧
        (∀ i j, (S'.family.test i).geometry.epsilon j ≤ (old.family.test (idx i)).geometry.epsilon j) ∧
        (∀ i j, j ∉ (P.request a).retainedJoins → (S'.family.test i).geometry.epsilon j ≤ cap j) ∧
        ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain := by
  intro a R' later room fit
  obtain ⟨a', shift, nonnegative, _, refines, compatible, room, joins, collar, serve⟩ :=
    P.nextBeyond a R' 0 later room fit
  exact ⟨a', shift, nonnegative, refines, compatible, room, joins, collar, serve⟩

end PreparedTerminalSuccessors

namespace OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.trackedHistories service regime within)

/-- The chart's own exact tracked replies supply the numerical
preparation, retaining the compact range of the original strips. -/
def terminalSuccessors (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (O : OrdinaryRoom n b) :
    PreparedTerminalSuccessors ((H).datum regime later targets probes order coherence) where
  Answer := P.answers.Answer
  request := P.answers.working
  admits := fun _ S => S.Exact ∧ TrackedFamily V near growth S.family S.evaluation ∧
    ∃ strip box, Tracked V near S.family strip box ∧ box ⊆ O.larger
  certified := fun a _ h => ⟨a, rfl, h.2.1⟩
  exact := fun _ _ h => h.1
  growth := by
    intro a S h L refines
    refine ⟨h.2.1.labels L refines, fun q => ?_⟩
    obtain ⟨B, state⟩ := h.1 q
    let M := (H).datum regime later targets probes order coherence
    change PacketLabelGrowth (M.pathSupply.state (S.history q)).family
      (M.pathSupply.state (S.history q)).evaluation L (growth L)
    rw [state]
    exact Hilbert16.FramePolynomial.framePolyLabelGrowth_reindex _ _ _ _ _ (h.2.1.labels L refines)
  tail := by
    rintro a S ⟨exact, held, strip, box, tracked, contains⟩ N
    exact ⟨S.reindexCofinal_exact _ (tendsto_add_atTop_nat N) exact,
      held.reindex _, _, box, tracked.reindex _, contains⟩
  nextBeyond := by
    intro a R' lead later hroom fit
    have fits : OrdinaryRoomFits C ((P.answers.working a).withRoom R'.ordinary) R' := by
      rwa [hroom]
    obtain ⟨a', shift, shift0, pastLead, refines, extension, fitted, joins, collar, serve⟩ :=
      exists_tracked_successor_class_beyond (within := within) a R' later fits O lead
    have fitted' : OrdinaryRoomFits C (P.answers.working a) (P.answers.working a') := by
      rwa [hroom] at fitted
    refine ⟨a', shift, shift0, pastLead, refines, extension, fitted', joins, collar, ?_⟩
    rintro cap cap0 old ⟨_, held, strip, box, tracked, contains⟩ clock
    obtain ⟨power, low, high, powers⟩ := held.power
    have range i sign j z (here : z ∈ ((old.family.test i).geometry.room sign j).domain) :
        (old.family.test i).ordinary.value z ∈ R'.ordinary.larger := by
      rw [hroom]
      refine ((old.family.test i).full_ordinary_range sign j z here ?_).2
      rw [← (old.family.test i).geometry_backstep, ← (old.family.test i).geometry.common_start sign j]
      exact here.1.le
    obtain ⟨N, next, exact, floor, succ, expr, listed, phase, _, replies, clock', tracked', held', _, angles, caps,
      rooms, rates⟩ :=
      serve cap cap0 old strip box tracked contains held clock range power low high (fun i => (powers i).ge)
    exact ⟨N, next, ⟨exact, held', _, box, tracked', contains⟩, exact, floor, succ, expr, listed, phase, replies, rates,
      clock', angles, caps, rooms⟩

#print axioms terminalSuccessors

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
