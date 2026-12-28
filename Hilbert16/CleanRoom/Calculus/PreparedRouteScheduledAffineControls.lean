import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.AffineReply
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineShort
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineAnswers
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineFamily
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # Announced precision on a retained affine chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.AffineListed Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (L : Space n ≃L[ℝ] Space n)

/-- An affine change keeps both the source precision and the side power. -/
def affineScheduledReplyControls (controls : ScheduledReplyControls V) :
    ScheduledReplyControls (affineServedChart (c := c) L V) :=
  ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
    controls.power_gt_two, controls.power_le⟩

theorem affine_lift_sameBeforeCeiling (W : PacketRequest m n k b)
    {R Q : PacketRequest m n k c} (same : R.SameBeforeCeiling Q) :
    (liftRequest L W R).SameBeforeCeiling (liftRequest L W Q) := by
  have h := sameBeforeCeiling_push (b := b) L same
  exact ⟨h.labels, h.retainedJoins, h.domainUses,
    congrArg (fun words => W.derivatives ∪ words) h.derivatives, h.transitions, h.normalizations,
    h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant,
    h.ordinary, h.ordinaryDomainRequirements⟩

/-- On the class fixed by the affine substitution, pull the very same
estimates that pay the source floor through the prescribed window.
Source: `04-calculus.tex:34–77,95–127,407–429`. -/
theorem affine_repliesAtControls (S : PreparedListAnswerData V Y G) (short : S.ShortWindows)
    {a : S.Answer} {part : Set (Fin v)} {family : ScheduledFamilyBounds m}
    {controls : ScheduledReplyControls V}
    (reply : S.RepliesAtControls a part (affineFamilyBounds b c L family) controls) :
    (affinePreparedAnswerData (c := c) L S short).RepliesAtControls a part family
      (affineScheduledReplyControls L controls) := by
  intro u index on subset ι reference within angular carried A seed lifts δ positive
  let W := (S.working a).select index
  let admitted := replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)
  let earlier := pushControlled b c L (W := admitted) reference
  have oldClass : (affineFamilyBounds b c L family).Contains earlier :=
    scheduledFamily_affine_push b c L (W := admitted) (A := reference) C.firstBand C.firstBand_zero within
  have original := carries_push (c := c) L (W := admitted)
    (V := V.atPower controls.power controls.power_gt_two controls.power_le) carried
  obtain ⟨J, paid, native⟩ := reply index on subset ι earlier oldClass
    (inAngularRooms_push L angular) original
    (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L (W := W.member e)
      (T := (A.withItems (pullRequest b c L ((S.working a).items (index e)))).test i) (seed e i))
    lifts δ positive
  obtain ⟨K, floor, pulled⟩ := pull_listReplyWithin_precision L (W := W) (A := A) (J := J) seed paid native
  refine ⟨K, floor, ?_⟩
  have same : (fun _ : Bool → Fin m → Tag => (affineGoodSweeps (b := b) (c := c) L (S.good a)).sets δ) =
      fun _ o => affinePacketInput k b c L ⁻¹' (S.good a).sets δ o :=
    funext fun _ => funext (affineGoodSweeps_sets L (S.good a) δ)
  change ListReplyWithinAt ((pullList (c := c) L (S.working a)).select index) A _ _ seed _
    (fun _ => (affineGoodSweeps (b := b) (c := c) L (S.good a)).sets δ)
    ((S.working a).controls.safeIntervalLength / 3) K
  rw [same]
  exact pulled

private theorem affine_laterSelected (S : PreparedListAnswerData V Y G) (short : S.ShortWindows)
    {a next : S.Answer} {part : Set (Fin v)} {R : ListRequest m n k v c}
    (old : LaterAnswerSelected S a part (liftList L (S.working a) R) next) :
    LaterAnswerSelected (affinePreparedAnswerData (c := c) L S short) a part R next := by
  obtain ⟨on, paid, joins, keep⟩ := old
  refine ⟨on, fun e he => ⟨pays_lift L (W₀ := (S.working a).member e)
    (R := R.member e) (paid e he).1, later_pull L (paid e he).2⟩, joins, fun fit background => ?_⟩
  obtain ⟨hl, hf⟩ := keep (fun e he => fits_lift L (W₀ := (S.working a).member e) (fit e he))
    (fun e he => affine_background_lift L (W := (S.working a).member e) (background e he))
  exact ⟨larger_lift L (O := R.controls.ordinary) hl,
    fun e he => fits_pull L (W₀ := (S.working a).member e) (O := R.controls.ordinary) (hf e he)⟩

/-- For initial, held and joinless requests the old chart sees the
rescaled reference class before choosing the angular ceiling. The cap
on a held join still covers its earlier maximum.
Source: `04-calculus.tex:34–77,95–127,407–432,505–537`. -/
theorem affine_announcesControls (S : ScheduledPreparedListAnswers V Y G)
    (short : S.toPreparedListAnswerData.ShortWindows) (announces : S.AnnouncesControls) :
    (affineScheduledPreparedListAnswers (c := c) L S short).AnnouncesControls where
  initial R family := by
    obtain ⟨old, controls, choose⟩ := announces.initial (pushRequest b c L R) (affineFamilyBounds b c L family)
    refine ⟨affineScheduledInitialClass L S.toPreparedListAnswerData short old,
      affineScheduledReplyControls L controls, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, model, reserve, reply⟩ :=
      choose (pushRequest b c L Q) ⟨sameBeforeCeiling_push L same.toSameBeforeCeiling, same.backstep, same.minimumSideWeight⟩ below
    exact ⟨a, pullRequest b c L W, on, fun e => congrArg (pullRequest b c L) (common e),
      later_pull_push L advances, joins, preimage_mono fits, jets, taylor, sameBeforeCeiling_pull L model,
      reserve, affine_repliesAtControls (c := c) (family := family) L S.toPreparedListAnswerData short reply⟩
  held a part R some on family := by
    obtain ⟨controls, cap, positive, dominates, select⟩ := announces.held a part
      (liftList L (S.working a) R) some on (affineFamilyBounds b c L family)
    refine ⟨affineScheduledReplyControls L controls, cap, positive, dominates, ?_⟩
    intro Q items same below advance words
    have liftedItems : (liftList L (S.working a) Q).items = (liftList L (S.working a) R).items := by
      funext e
      exact congrArg (liftRequest L ((S.working a).items e)) (congrFun items e)
    obtain ⟨next, chosen, reply⟩ := select (liftList L (S.working a) Q) liftedItems
      ⟨affine_lift_sameBeforeCeiling L (S.working a).controls same.toSameBeforeCeiling,
        same.backstep, same.minimumSideWeight⟩ below
      (fun e he => later_lift L (W₀ := (S.working a).member e) (advance e he))
      (fun e he => affine_held_lift L (W := (S.working a).member e) (R := Q.member e) (words e he))
    exact ⟨next, affine_laterSelected L S.toPreparedListAnswerData short chosen,
      affine_repliesAtControls (c := c) (family := family) L S.toPreparedListAnswerData short reply⟩
  joinless a part some on joinless R₀ T family := by
    obtain ⟨bound, controls, select⟩ := announces.joinless a part some on joinless
      (liftList L (S.working a) R₀) T (affineFamilyBounds b c L family)
    refine ⟨bound, affineScheduledReplyControls L controls, ?_⟩
    intro Q same items jets taylor advance
    obtain ⟨next, chosen, newJet, newTaylor, reply⟩ := select (liftList L (S.working a) Q)
      ⟨affine_lift_sameBeforeCeiling L (S.working a).controls same.toSameBeforeCeiling,
        same.backstep, same.minimumSideWeight⟩
      (fun e he => congrArg (liftRequest L ((S.working a).items e)) (items e he))
      jets taylor (fun e he => later_lift L (W₀ := (S.working a).member e) (advance e he))
    exact ⟨next, affine_laterSelected L S.toPreparedListAnswerData short chosen, newJet, newTaylor,
      affine_repliesAtControls (c := c) (family := family) L S.toPreparedListAnswerData short reply⟩

#print axioms affine_repliesAtControls
#print axioms affine_announcesControls

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
