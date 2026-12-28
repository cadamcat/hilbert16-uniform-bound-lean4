import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared derivative schedules on a smaller product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {U : Set (Space n)} {X : Set (Space k)}

/-- Restriction keeps each original answer whose ordinary box lies over the
smaller real room, with the original working requests and reserves.
Source: `03-separation.tex:91–112,142–172` and `04-calculus.tex:34–77,223–241`. -/
def PreparedListAnswerData.recut (S : PreparedListAnswerData V L G) (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    PreparedListAnswerData (V.recut context) (fun e => recutAtom (L e) context (inside e)) G where
  Answer := { a : S.Answer // ∀ e, S.On a {e} → ∀ t : Space n,
    (fun j => (t j : ℂ)) ∈ (S.working a).controls.ordinary.larger → t ∈ U }
  working a := S.working a.val
  On a := S.On a.val
  on_subset a := S.on_subset a.val
  cuts a e on := (S.cuts a.val e on).product (productOfInside (inside e) nonempty)
  cuts_canonical a e on := S.cuts_canonical a.val e on
  ordinary a := a.property
  fits a := S.fits a.val
  good a := S.good a.val
  reserve a := S.reserve a.val
  reserve_nonnegative a := S.reserve_nonnegative a.val
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    let room (e : Fin v) := productOfInside (inside e) nonempty
    have old := S.reply a.val index on ι reference angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) lifts δ positive
    exact old.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

private def recutSelectedAnswer (S : PreparedListAnswerData V L G) (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty)
    (a : (S.recut context inside nonempty).Answer) {part : Set (Fin v)}
    (some : part.Nonempty) (on : S.On a.val part) {R : ListRequest m n k v b} {next : S.Answer}
    (selected : LaterAnswerSelected S a.val part R next) : (S.recut context inside nonempty).Answer := by
  refine ⟨next, ?_⟩
  obtain ⟨e, he⟩ := some
  have room := (refines_iff.mp (selected.2.1 e he).2.1).1.larger
  exact fun _ _ t ht => a.property e (S.on_subset a.val _ _ (singleton_subset_iff.mpr he) on) t (room ht)

/-- A real product restriction restricts the initial box before setting its
ceiling. Later requests reuse the paid words and the original smaller boxes. -/
def ScheduledPreparedListAnswers.recut (S : ScheduledPreparedListAnswers V L G) (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    ScheduledPreparedListAnswers (V.recut context) (fun e => recutAtom (L e) context (inside e)) G where
  toPreparedListAnswerData := S.toPreparedListAnswerData.recut context inside nonempty
  initial R := by
    obtain ⟨O, small, large, real⟩ := exists_roomInside context.1 context.2.1 R.ordinary
    obtain ⟨cls⟩ := S.initial (R.withRoom O)
    refine ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains,
      cls.orderBound, cls.model, cls.reserveBound, cls.reserve_nonnegative, ?_⟩⟩
    intro Q same below
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, model, reserve⟩ :=
      cls.select (Q.withRoom O) (same.withRoom O) below
    have first : LaterRequestExtension Q (Q.withRoom O) :=
      later_withRoom Q (same.ordinary.symm ▸ small) (same.ordinary.symm ▸ large)
    refine ⟨⟨a, fun e _ t ht => real t ((refines_iff.mp advance.1).1.larger ?_)⟩,
      W, on, common, laterRequestExtension_trans first advance, joins, fits, jet, taylor, model, reserve⟩
    rw [← common e]
    exact ht
  later a part R some on advance words := by
    obtain ⟨next, selected⟩ := S.later a.val part R some on advance words
    exact ⟨recutSelectedAnswer S.toPreparedListAnswerData context inside nonempty a some on selected, selected⟩
  later_bounded a part some on joinless R₀ T := by
    obtain ⟨bound, select⟩ := S.later_bounded a.val part some on joinless R₀ T
    refine ⟨bound, fun R joins items jet taylor advance => ?_⟩
    obtain ⟨next, selected, nextJet, nextTaylor⟩ := select R joins items jet taylor advance
    exact ⟨recutSelectedAnswer S.toPreparedListAnswerData context inside nonempty a some on selected,
      selected, nextJet, nextTaylor⟩

/-- The restricted answers certify their original short sweep windows. -/
theorem PreparedListAnswerData.ShortWindows.recut {S : PreparedListAnswerData V L G} (short : S.ShortWindows)
    (context : Inside C U X) (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    (S.recut context inside nonempty).ShortWindows where
  fits a := short.fits a.val
  orders a := short.orders a.val
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    let room (e : Fin v) := productOfInside (inside e) nonempty
    have old := short.reply a.val index on ι reference angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) lifts δ positive
    exact old.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

#print axioms PreparedListAnswerData.recut
#print axioms ScheduledPreparedListAnswers.recut
#print axioms PreparedListAnswerData.ShortWindows.recut

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
