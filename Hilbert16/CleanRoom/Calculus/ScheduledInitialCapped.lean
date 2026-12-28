import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CappedOldAnswerClass
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
/-! # Numerical selection in a prepared finite word class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure
  (laterRequestExtension_withBackstep)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {A : PreparedListAnswerData V L G}

/-- Restrict the angles and raise the backstep in a finite word class
while keeping the receipt of the actual selected answer.
Source: `03-separation.tex:133–147,191–205`; `04-calculus.tex:34–77`. -/
theorem ScheduledInitialClass.selectCappedWithReceipt {R Q : PacketRequest m n k b}
    (cls : ScheduledInitialClass A R) {Receipt : A.Answer → Prop}
    (same : R.SameBeforeCeiling Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (padding : ℝ) (padding_nonnegative : 0 ≤ padding)
    (select : ∀ T, R.SameBeforeCeiling T →
      T.backstep = Q.backstep + padding + 1 → T.minimumSideWeight = Q.minimumSideWeight → (∀ j ∈ T.retainedJoins, T.maximumJoinEpsilon j ≤ cls.ceiling j) →
      ∃ a W, A.On a univ ∧ (∀ e, (A.working a).member e = W) ∧ LaterRequestExtension T W ∧
        W.retainedJoins = T.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
        cls.model.SameBeforeCeiling W ∧ A.reserve a ≤ cls.reserveBound ∧ Receipt a)
    (below : ∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (cls.ceiling j) (cap j)) :
    ∃ a W, A.On a univ ∧ (∀ e, (A.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ (∀ j, W.maximumJoinEpsilon j ≤ cap j) ∧
      Q.backstep + padding < W.backstep ∧ R.derivatives ⊆ W.derivatives ∧
      cls.room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ A.reserve a ≤ cls.reserveBound ∧ Receipt a := by
  let low := Q.lowerAngles cap positive
  have extendLow : LaterRequestExtension Q low :=
    ⟨(Q.pays_lowerAngles cap positive).refines,
      fun j hj => le_min le_rfl ((below j hj).trans (min_le_right _ _)),
      fun _ h => h, le_rfl, le_rfl, fun _ h absent => (absent h).elim, fun _ h _ => h⟩
  let back := Q.backstep + padding + 1
  have longer : low.backstep ≤ back := by
    change Q.backstep ≤ Q.backstep + padding + 1
    linarith
  let ask := low.withBackstep back longer
  have extend : LaterRequestExtension Q ask := laterRequestExtension_withBackstep extendLow back longer
  have sameAsk : R.SameBeforeCeiling ask :=
    same.trans ((Q.sameBeforeCeiling_lowerAngles cap positive).trans
      (sameBeforeCeiling_withBackstep low back longer))
  have belowAsk (j : Fin m) (hj : j ∈ ask.retainedJoins) : ask.maximumJoinEpsilon j ≤ cls.ceiling j :=
    (min_le_left _ _).trans ((below j hj).trans (min_le_left _ _))
  obtain ⟨a, W, on, common, advance, joins, covered, jet, taylor, model, reserve, receipt⟩ :=
    select ask sameAsk rfl rfl belowAsk
  have pay := refines_iff.mp advance.1
  refine ⟨a, W, on, common, laterExtension_trans extend advance, joins,
    fun j => (pay.1.angle j).trans (Q.lowerAngles_below cap positive j), ?_, ?_,
    covered, jet, taylor, model, reserve, receipt⟩
  · have paidBack := pay.1.backstep
    change Q.backstep + padding + 1 ≤ W.backstep at paidBack
    linarith
  · rw [← sameAsk.derivatives]
    exact pay.2.words

/-- The capped request keeps the announced words and admission reserve
of its selected answer. -/
theorem ScheduledInitialClass.selectCapped {R Q : PacketRequest m n k b}
    (cls : ScheduledInitialClass A R) (same : R.SameBeforeCeiling Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (padding : ℝ) (padding_nonnegative : 0 ≤ padding)
    (below : ∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (cls.ceiling j) (cap j)) :
    ∃ a W, A.On a univ ∧ (∀ e, (A.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ (∀ j, W.maximumJoinEpsilon j ≤ cap j) ∧
      Q.backstep + padding < W.backstep ∧ R.derivatives ⊆ W.derivatives ∧
      cls.room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ A.reserve a ≤ cls.reserveBound := by
  obtain ⟨a, W, on, common, advance, joins, ceilings, clock, words, room, jet, taylor, model, reserve, _⟩ :=
    cls.selectCappedWithReceipt (Receipt := fun _ => True) same cap positive padding padding_nonnegative
      (fun T shape _ _ small => by
      obtain ⟨a, W, on, common, advance, joins, room, jet, taylor, model, reserve⟩ := cls.select T shape small
      exact ⟨a, W, on, common, advance, joins, room, jet, taylor, model, reserve, trivial⟩)
      below
  exact ⟨a, W, on, common, advance, joins, ceilings, clock, words, room, jet, taylor, model, reserve⟩

/-- The capped request keeps the announced precision and side power
on the same selected answer as its other finite controls. -/
theorem ScheduledInitialClass.selectCappedAtControls {R Q : PacketRequest m n k b}
    (cls : ScheduledInitialClass A R) {controls : ScheduledReplyControls V} {family : ScheduledFamilyBounds m} (select : cls.SelectsAt family controls)
    (same : R.SameBeforeCeiling Q) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (padding : ℝ) (padding_nonnegative : 0 ≤ padding)
    (backstep : Q.backstep + padding + 1 = R.backstep) (side : Q.minimumSideWeight = R.minimumSideWeight)
    (below : ∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (cls.ceiling j) (cap j)) :
    ∃ a W, A.On a univ ∧ (∀ e, (A.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ (∀ j, W.maximumJoinEpsilon j ≤ cap j) ∧
      Q.backstep + padding < W.backstep ∧ R.derivatives ⊆ W.derivatives ∧
      cls.room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ A.reserve a ≤ cls.reserveBound ∧ A.RepliesAtControls a univ family controls :=
  cls.selectCappedWithReceipt same cap positive padding padding_nonnegative
    (fun T before back weight => select T ⟨before, back.trans backstep, weight.trans side⟩) below

#print axioms ScheduledInitialClass.selectCapped
#print axioms ScheduledInitialClass.selectCappedAtControls

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
