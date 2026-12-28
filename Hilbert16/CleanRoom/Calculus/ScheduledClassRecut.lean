import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.SweptListRecut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.RequestRooms.AngularRooms
/-! # The source floor on a common product restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListAnswers

open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {U : Set (Space n)} {X : Set (Space k)}

  {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V Y G)
  (context : Inside C U X) (inside : ∀ i, Inside (Y i).core U X) (nonempty : X.Nonempty)

theorem shortSourceFloor_recut (a : (S.recut context inside nonempty).Answer) {floor : ℝ}
    (paid : S.ShortSourceFloor a.val floor) :
    (S.recut context inside nonempty).ShortSourceFloor a floor := by
  intro u index on ι A angular carried seed lifts δ hδ
  let room (e : Fin v) : ProductRoom (Y e).core := productOfInside (inside e) nonempty
  obtain ⟨J, rate, lift, cutoff, chosen, background, grows, far, common, ready, column⟩ :=
    paid index on ι A angular ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) lifts δ hδ
  refine ⟨J.product (productOfInside context nonempty) (fun e => room (index e)) (fun _ => rfl),
    rate, lift, cutoff, chosen, background, fun e Q small => (room (index e)).toLabelGrowth (grows e Q small),
    far, common, ready, fun e i u after target good => ?_⟩
  have h := column e i u after target good
  exact ⟨h.growth, h.entering, h.background_growth, h.background_entering⟩

/-- Refit the room before choosing the old class and keep its source
floor at the actual selected answer. -/
theorem measuredInitial_recut (measured : S.MeasuredInitial) :
    (S.recut context inside nonempty).MeasuredInitial := by
  intro R
  obtain ⟨O, small, large, real⟩ := exists_roomInside context.1 context.2.1 R.ordinary
  obtain ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, serve⟩ := measured (R.withRoom O)
  refine ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, ?_⟩
  intro Q same below
  obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, paid⟩ :=
    serve (Q.withRoom O) (same.withRoom O) below
  have first : LaterRequestExtension Q (Q.withRoom O) :=
    later_withRoom Q (same.ordinary.symm ▸ small) (same.ordinary.symm ▸ large)
  let a' : (S.recut context inside nonempty).Answer := ⟨a, by
    intro e _ t ht
    apply real t
    apply (refines_iff.mp advance.1).1.larger
    rw [← common e]
    exact ht⟩
  exact ⟨a', W, on, common, laterRequestExtension_trans first advance, joins, fits, jet, taylor, shaped,
    S.shortSourceFloor_recut context inside nonempty a' paid⟩

/-- Each later ordinary room is inside the previous one, so the same
class bound and the same answers apply to the recut. -/
theorem measuredLater_recut (measured : S.MeasuredLater) :
    (S.recut context inside nonempty).MeasuredLater := by
  intro a P some on R₀ T
  obtain ⟨bound, floor, positive, serve⟩ := measured a.1 P some on R₀ T
  refine ⟨bound, floor, positive, ?_⟩
  intro R joinsR same jetR taylorR extension
  obtain ⟨next, ⟨on', paid, joins, room⟩, rate, size⟩ := serve R joinsR same jetR taylorR extension
  obtain ⟨e, he⟩ := some
  have small := (refines_iff.mp (paid e he).1.refines).1.larger
  have old := (refines_iff.mp (extension e he).1).1.larger
  let a' : (S.recut context inside nonempty).Answer :=
    ⟨next, fun _ _ t here => a.2 e (S.on_subset a.1 _ _ (singleton_subset_iff.mpr he) on) t (old (small here))⟩
  exact ⟨a', ⟨on', paid, joins, room⟩, S.shortSourceFloor_recut context inside nonempty a' rate, size⟩

#print axioms measuredInitial_recut
#print axioms measuredLater_recut

end Hilbert16.CleanRoom.JointGrowth.ListAnswers
