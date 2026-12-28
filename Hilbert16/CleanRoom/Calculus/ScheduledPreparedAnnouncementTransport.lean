import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReplyTransport
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
/-! # Announced controls on restricted prepared charts -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private recutSelectedAnswer from Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : ScheduledPreparedListAnswers V L G}

/-- Use the original finite classes and their literal estimates on the
same real frame. -/
theorem ScheduledPreparedListAnswers.AnnouncesControls.sameFrame (announced : S.AnnouncesControls)
    (frame : SameFrame C D) : (S.sameFrame frame).AnnouncesControls where
  initial R family := by
    obtain ⟨cls, controls, select⟩ := announced.initial R family
    let cls' : ScheduledInitialClass (S.sameFrame frame).toPreparedListAnswerData R :=
      ⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
        cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩
    refine ⟨cls', ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
      controls.power_gt_two, controls.power_le⟩, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply⟩ := select Q same below
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply.sameFrame frame⟩
  held a part R nonempty on family := by
    obtain ⟨controls, cap, positive, dominates, select⟩ := announced.held a part R nonempty on family
    refine ⟨⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
      controls.power_gt_two, controls.power_le⟩, cap, positive, dominates, ?_⟩
    intro Q items same below advance words
    obtain ⟨next, selected, reply⟩ := select Q items same below advance words
    exact ⟨next, selected, reply.sameFrame frame⟩
  joinless a part nonempty on free R₀ T family := by
    obtain ⟨bound, controls, select⟩ := announced.joinless a part nonempty on free R₀ T family
    refine ⟨bound, ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
      controls.power_gt_two, controls.power_le⟩, ?_⟩
    intro R same items jet taylor advance
    obtain ⟨next, selected, nextJet, nextTaylor, reply⟩ := select R same items jet taylor advance
    exact ⟨next, selected, nextJet, nextTaylor, reply.sameFrame frame⟩

/-- Keep each source floor and cap the announced power by the smaller
chart power. -/
theorem ScheduledPreparedListAnswers.AnnouncesControls.atPower (announced : S.AnnouncesControls)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) : (S.atPower low high).AnnouncesControls where
  initial R family := by
    obtain ⟨cls, controls, select⟩ := announced.initial R family
    let cls' : ScheduledInitialClass (S.atPower low high).toPreparedListAnswerData R :=
      ⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
        cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩
    refine ⟨cls', ⟨controls.sourcePrecision, controls.sourcePrecision_positive, min controls.power p,
      lt_min controls.power_gt_two low, min_le_right _ _⟩, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply⟩ := select Q same below
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply.atPower low high⟩
  held a part R nonempty on family := by
    obtain ⟨controls, cap, positive, dominates, select⟩ := announced.held a part R nonempty on family
    refine ⟨⟨controls.sourcePrecision, controls.sourcePrecision_positive, min controls.power p,
      lt_min controls.power_gt_two low, min_le_right _ _⟩, cap, positive, dominates, ?_⟩
    intro Q items same below advance words
    obtain ⟨next, selected, reply⟩ := select Q items same below advance words
    exact ⟨next, selected, reply.atPower low high⟩
  joinless a part nonempty on free R₀ T family := by
    obtain ⟨bound, controls, select⟩ := announced.joinless a part nonempty on free R₀ T family
    refine ⟨bound, ⟨controls.sourcePrecision, controls.sourcePrecision_positive, min controls.power p,
      lt_min controls.power_gt_two low, min_le_right _ _⟩, ?_⟩
    intro R same items jet taylor advance
    obtain ⟨next, selected, nextJet, nextTaylor, reply⟩ := select R same items jet taylor advance
    exact ⟨next, selected, nextJet, nextTaylor, reply.atPower low high⟩

/-- Recut the initial room before its controls are fixed. Later classes
reuse their working boxes, precision floors and side powers. -/
theorem ScheduledPreparedListAnswers.AnnouncesControls.recut (announced : S.AnnouncesControls)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    (S.recut context inside nonempty).AnnouncesControls where
  initial R family := by
    obtain ⟨O, small, large, real⟩ := exists_roomInside context.1 context.2.1 R.ordinary
    obtain ⟨cls, controls, select⟩ := announced.initial (R.withRoom O) family
    have choose : ∀ Q, R.SameExceptAngles Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
        ∃ (a : (S.recut context inside nonempty).Answer) (W : PacketRequest m n k b),
          S.On a.val univ ∧ (∀ e, (S.working a.val).member e = W) ∧ LaterRequestExtension Q W ∧
          W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
          cls.model.SameBeforeCeiling W ∧ S.reserve a.val ≤ cls.reserveBound ∧
          S.toPreparedListAnswerData.RepliesAtControls a.val univ family controls := by
      intro Q same below
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply⟩ :=
        select (Q.withRoom O) ⟨same.toSameBeforeCeiling.withRoom O, same.backstep, same.minimumSideWeight⟩ below
      have first : LaterRequestExtension Q (Q.withRoom O) :=
        later_withRoom Q (same.ordinary.symm ▸ small) (same.ordinary.symm ▸ large)
      refine ⟨⟨a, fun e _ t ht => real t ((refines_iff.mp advance.1).1.larger ?_)⟩,
        W, on, common, laterRequestExtension_trans first advance, joins, fits, jet, taylor, model, reserve, reply⟩
      rw [← common e]
      exact ht
    let cls' : ScheduledInitialClass (S.recut context inside nonempty).toPreparedListAnswerData R :=
      ⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
        cls.model, cls.reserveBound, cls.reserve_nonnegative, fun Q same below => by
          obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve⟩ :=
            cls.select (Q.withRoom O) (same.withRoom O) below
          have first : LaterRequestExtension Q (Q.withRoom O) :=
            later_withRoom Q (same.ordinary.symm ▸ small) (same.ordinary.symm ▸ large)
          refine ⟨⟨a, fun e _ t ht => real t ((refines_iff.mp advance.1).1.larger ?_)⟩,
            W, on, common, laterRequestExtension_trans first advance, joins, fits, jet, taylor, model, reserve⟩
          rw [← common e]
          exact ht⟩
    refine ⟨cls', ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
      controls.power_gt_two, controls.power_le⟩, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply⟩ := choose Q same below
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, reply.recut context inside nonempty⟩
  held a part R some on family := by
    obtain ⟨controls, cap, positive, dominates, select⟩ := announced.held a.val part R some on family
    refine ⟨⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
      controls.power_gt_two, controls.power_le⟩, cap, positive, dominates, ?_⟩
    intro Q items same below advance words
    obtain ⟨next, selected, reply⟩ := select Q items same below advance words
    exact ⟨recutSelectedAnswer S.toPreparedListAnswerData context inside nonempty a some on selected,
      selected, reply.recut context inside nonempty⟩
  joinless a part some on free R₀ T family := by
    obtain ⟨bound, controls, select⟩ := announced.joinless a.val part some on free R₀ T family
    refine ⟨bound, ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
      controls.power_gt_two, controls.power_le⟩, ?_⟩
    intro R same items jet taylor advance
    obtain ⟨next, selected, nextJet, nextTaylor, reply⟩ := select R same items jet taylor advance
    exact ⟨recutSelectedAnswer S.toPreparedListAnswerData context inside nonempty a some on selected,
      selected, nextJet, nextTaylor, reply.recut context inside nonempty⟩

#print axioms ScheduledPreparedListAnswers.AnnouncesControls.sameFrame
#print axioms ScheduledPreparedListAnswers.AnnouncesControls.atPower
#print axioms ScheduledPreparedListAnswers.AnnouncesControls.recut

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
