import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
/-! # Exact preparation of terminal successors

A prepared successor fixes its reached request and anchor shift before
applying it to a family. The late members retain their histories,
comparisons, rate-only bounds, and the rooms of the preceding tests.
Source: `03-separation.tex:91–112,142–172,1335–1392`; `04-calculus.tex:46–77,245–313`.
-/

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

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
