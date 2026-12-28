import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReplyTransport
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
/-! # The common order and precision on a restricted product

First fit the ordinary room to the new real domain. Every later
room is contained in the preceding one, so the same answers pay
both order bounds and the precision at the selected power.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private recutSelectedAnswer from Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}
  {U : Set (Space n)} {X : Set (Space k)}
  (context : Inside C U X) (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty)

theorem FullFloor.recut {a : (S.recut context inside nonempty).Answer}
    {part : Set (Fin v)} {r : ℝ} {positive : 0 < r}
    (h : S.FullFloor a.val part r positive) :
    (S.recut context inside nonempty).FullFloor a part r positive :=
  fun family => RepliesAtControls.recut (S := S) (a := a)
    (controls := ⟨r, positive, V.power, V.room, le_rfl⟩) (family := family) (part := part)
    context inside nonempty (h family)

theorem UniformFloors.recut (measured : S.UniformFloors) :
    (S.recut context inside nonempty).UniformFloors where
  initial R := by
    obtain ⟨O, small, large, real⟩ := exists_roomInside context.1 context.2.1 R.ordinary
    obtain ⟨cls, r, pos, serve⟩ := measured.initial (R.withRoom O)
    have read (Q : PacketRequest m n k b) (same : R.SameBeforeCeiling Q)
        (below : ∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) :
        ∃ (a : (S.recut context inside nonempty).Answer) (W : PacketRequest m n k b),
          S.On a.val univ ∧ (∀ e, (S.working a.val).member e = W) ∧ LaterRequestExtension Q W ∧
          W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
          cls.model.SameBeforeCeiling W ∧ S.reserve a.val ≤ cls.reserveBound ∧
          S.FullFloor a.val univ r pos := by
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, floor⟩ :=
        serve (Q.withRoom O) (same.withRoom O) below
      have first : LaterRequestExtension Q (Q.withRoom O) :=
        later_withRoom Q (same.ordinary.symm ▸ small) (same.ordinary.symm ▸ large)
      refine ⟨⟨a, fun e _ t ht => real t ((refines_iff.mp advance.1).1.larger ?_)⟩,
        W, on, common, laterRequestExtension_trans first advance, joins, fits, jet, taylor, model,
        reserve, floor False.elim⟩
      rw [← common e]
      exact ht
    let chosen : ScheduledInitialClass (S.recut context inside nonempty) R :=
      ⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
        cls.model, cls.reserveBound, cls.reserve_nonnegative, fun Q same below => by
          obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, _⟩ := read Q same below
          exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve⟩⟩
    refine ⟨chosen, r, pos, fun Q same below => ?_⟩
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve, paid⟩ := read Q same below
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve,
      fun _ => paid.recut context inside nonempty (a := a)⟩
  later a part some on R₀ T := by
    obtain ⟨bound, r, pos, serve⟩ := measured.later a.val part some on R₀ T
    refine ⟨bound, r, pos, fun R joins items jet taylor advance held entries => ?_⟩
    obtain ⟨next, selected, floor, size⟩ := serve R joins items jet taylor advance held entries
    let a' := recutSelectedAnswer S context inside nonempty a some on selected.scheduled
    exact ⟨a', selected, floor.recut context inside nonempty (a := a'), size⟩

#print axioms FullFloor.recut
#print axioms UniformFloors.recut

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
