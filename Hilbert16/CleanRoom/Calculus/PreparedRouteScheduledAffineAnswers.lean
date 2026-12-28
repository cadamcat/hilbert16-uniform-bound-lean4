import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.AffineReply
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineReserve
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineShort
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Scheduled affine list answers on the pulled ordinary chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.AffineListed
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}
  (L : Space n ≃L[ℝ] Space n)

/-- An affine later request on a held domain expands only into
already announced derivative words. The owners and labels do not
change. Source: `04-calculus.tex:95–127,223–241,505–534`. -/
theorem affine_held_lift {W : PacketRequest m n k b} {R : PacketRequest m n k c}
    (kept : HeldDemandsKept (pullRequest b c L W) R) :
    HeldDemandsKept W (liftRequest L W R) := by
  refine ⟨?_, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
    kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩
  intro held
  change W.derivatives ∪ pushWords L R.derivatives ⊆ W.derivatives
  exact Finset.union_subset (fun _ h => h)
    ((pushWords_mono L (kept.words held)).trans (pushWords_pullWords_subset L W.derivatives))

/-- The inverse affine change takes the closure of the lifted room
into the fitted background domains of the new request.
Source: `04-calculus.tex:46–77,95–158`. -/
theorem affine_background_lift {K : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {R : PacketRequest m n k c} {O : OrdinaryRoom n c}
    (fit : BackgroundRoomFits (affineCore b c L K) ((pullRequest b c L W).withRoom O) R) :
    BackgroundRoomFits K (W.withRoom (affineRoom c b L.symm O)) (liftRequest L W R) := by
  intro l sign α last fresh z hz
  have inside : complexAffineOrdinary c b L.symm z ∈ closure O.larger :=
    (closure_preimage_affine (b := c) (c := b) L.symm O.larger).subset hz
  have h := fit l sign α last fresh inside
  change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈
    ((K.backgroundAtlas l).coefficient sign (α.terminalExponent last)).domain at h
  rwa [complexAffineOrdinary_right_inv] at h

private theorem scheduledAffineShortReply (S : PreparedListAnswerData V Y G) (short : S.ShortWindows)
    (a : S.Answer) {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)) {ι : Type}
    (reference : ControlledPacketTests F c
      (replyReferenceRequest (pullRequest b c L (S.working a).controls) (S.reserve a) (S.reserve_nonnegative a)) ι)
    (angular : reference.InAngularRooms) (carried : (affineServedChart (c := c) L V).carrier.Carries reference) :
    let A := reference.weaken
      (refines_replyReference (pullRequest b c L (S.working a).controls) (S.reserve_nonnegative a)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (affineCore b c L (Y (index e)).core)
      ((A.withItems (pullRequest b c L ((S.working a).items (index e)))).test i),
    (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
    ListReplyWithin ((pullList (c := c) L (S.working a)).select index) A
      (fun e => affineFrameAtom L (Y (index e)))
      (fun e => affineCuts L (S.cuts a (index e)
        (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))) seed
      (fun e Q => pulledGrowth c L Q (G (index e) (pushRequest b c L Q)))
      (fun _ => (affineGoodSweeps (b := b) (c := c) L (S.good a)).sets δ)
      ((S.working a).controls.safeIntervalLength / 3) := by
  intro A seed lifts δ positive
  let old := pushControlled b c L (W := replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)) reference
  have reply := short.reply a index on ι old
    (inAngularRooms_push L angular) (carries_push L carried)
    (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L
      (W := ((S.working a).select index).member e)
      (T := (A.withItems (pullRequest b c L ((S.working a).items (index e)))).test i) (seed e i)) lifts δ positive
  have pulled := pull_listReplyWithin L (W := (S.working a).select index) seed reply
  have same : (fun _ : Bool → Fin m → Tag => (affineGoodSweeps (b := b) (c := c) L (S.good a)).sets δ) =
      fun _ o => affinePacketInput k b c L ⁻¹' (S.good a).sets δ o :=
    funext fun _ => funext (affineGoodSweeps_sets L (S.good a) δ)
  rw [same]
  exact pulled

/-- The selected answer, its reserve and the short windows pass together
through an affine ordinary change.
Source: `04-calculus.tex:42–77,95–127,223–241,1121–1133`. -/
def affinePreparedAnswerData (S : PreparedListAnswerData V Y G) (short : S.ShortWindows) :
    PreparedListAnswerData (affineServedChart (c := c) L V) (fun e => affineFrameAtom L (Y e))
      (fun e Q => pulledGrowth c L Q (G e (pushRequest b c L Q))) where
  Answer := S.Answer
  working a := pullList (c := c) L (S.working a)
  On := S.On
  on_subset := S.on_subset
  cuts a e h := affineCuts L (S.cuts a e h)
  cuts_canonical a e h t ht := S.cuts_canonical a e h t ht
  ordinary a e h t ht := by
    have ht' : (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ (S.working a).controls.ordinary.larger := by
      have e1 := complexAffineOrdinary_real b c L t
      change complexAffineOrdinary b c L (fun j => (t j : ℂ)) ∈ (S.working a).controls.ordinary.larger at ht
      rw [e1] at ht
      exact ht
    exact S.ordinary a e h _ ht'
  fits a e h := by
    obtain ⟨h1, h2, h3⟩ := S.fits a e h
    have room : closure (complexAffineOrdinary b c L ⁻¹' (S.working a).controls.ordinary.larger) ⊆
        complexAffineOrdinary b c L ⁻¹' closure (S.working a).controls.ordinary.larger := by
      rw [closure_preimage_affine]
    exact ⟨ordinaryRoomFits_affine L (S := PacketRequest.empty (S.working a).controls.ordinary)
        (S' := { (S.working a).member e with ordinaryDomainRequirements := [] }) rfl rfl rfl rfl rfl rfl room
        (fun U hU => absurd hU List.not_mem_nil) h1,
      backgroundRoomFits_affine L (S := PacketRequest.empty (S.working a).controls.ordinary)
        (S' := (S.working a).member e) rfl rfl rfl rfl room h2, roomInRequirements_pull L h3⟩
  good a := affineGoodSweeps (b := b) (c := c) L (S.good a)
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a u index on ι reference angular carried seed lifts δ positive := by
    exact (scheduledAffineShortReply L S short a index on reference angular carried seed lifts δ positive).full (by
      have hw := (S.working a).controls.safeIntervalLength_positive
      change (S.working a).controls.safeIntervalLength / 3 ≤ (S.working a).controls.safeIntervalLength
      linarith)

theorem affinePreparedAnswerData_short (S : PreparedListAnswerData V Y G) (short : S.ShortWindows) :
    (affinePreparedAnswerData (c := c) L S short).ShortWindows where
  fits a := by
    change closure (complexAffineOrdinary b c L ⁻¹' (S.working a).controls.ordinary.larger) ⊆
      complexAffineOrdinary b c L ⁻¹' (S.good a).sweeps.near
    rw [closure_preimage_affine]
    exact preimage_mono (short.fits a)
  orders a := short.orders a
  reply a u index on ι reference angular carried seed lifts δ positive :=
    scheduledAffineShortReply L S short a index on reference angular carried seed lifts δ positive

/-- The working class, reserve bound, and ceiling are fixed at the
pushed finite request. The ordinary room pulls back by the actual map.
Source: `04-calculus.tex:34–77,95–127,505–534`. -/
def affineScheduledInitialClass (S : PreparedListAnswerData V Y G) (short : S.ShortWindows)
    {R : PacketRequest m n k c} (old : ScheduledInitialClass S (pushRequest b c L R)) :
    ScheduledInitialClass (affinePreparedAnswerData L S short) R where
  ceiling := old.ceiling
  ceiling_positive := old.ceiling_positive
  room := complexAffineOrdinary b c L ⁻¹' old.room
  room_open := old.room_open.preimage (complexAffineOrdinary_continuous b c L)
  room_contains := complexify_affine_mem L old.room_contains
  orderBound := old.orderBound
  model := pullRequest b c L old.model
  reserveBound := old.reserveBound
  reserve_nonnegative := old.reserve_nonnegative
  select Q same below := by
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, model, reserve⟩ :=
      old.select (pushRequest b c L Q) (sameBeforeCeiling_push L same) below
    exact ⟨a, pullRequest b c L W, on, fun e => congrArg (pullRequest b c L) (common e),
      later_pull_push L advances, joins, preimage_mono fits, jets, taylor, sameBeforeCeiling_pull L model, reserve⟩

/-- The selected requests, including the later bounded template, are
transported with their original answer indices.
Source: `04-calculus.tex:34–77,95–127,505–534`. -/
def affineScheduledPreparedListAnswers (S : ScheduledPreparedListAnswers V Y G)
    (short : S.toPreparedListAnswerData.ShortWindows) :
    ScheduledPreparedListAnswers (affineServedChart (c := c) L V) (fun e => affineFrameAtom L (Y e))
      (fun e Q => pulledGrowth c L Q (G e (pushRequest b c L Q))) where
  toPreparedListAnswerData := affinePreparedAnswerData L S.toPreparedListAnswerData short
  initial R := (S.initial (pushRequest b c L R)).map (affineScheduledInitialClass L S.toPreparedListAnswerData short)
  later a P R hP hOn hlater allowed := by
    obtain ⟨a', hOn', h1, h2, h3⟩ := S.later a P (liftList L (S.working a) R) hP hOn
      (fun e he => later_lift L (W₀ := (S.working a).member e) (hlater e he))
      (fun e he => affine_held_lift L (W := (S.working a).member e) (R := R.member e) (allowed e he))
    refine ⟨a', hOn', fun e he => ⟨pays_lift L (W₀ := (S.working a).member e)
      (R := R.member e) (h1 e he).1, later_pull L (h1 e he).2⟩, h2, fun hfit background => ?_⟩
    obtain ⟨hl, hf⟩ := h3 (fun e he => fits_lift L (W₀ := (S.working a).member e) (hfit e he))
      (fun e he => affine_background_lift L (W := (S.working a).member e) (background e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (S.working a).member e) (O := R.controls.ordinary) (hf e he)⟩
  later_bounded a P hP hOn hret R₀ T := by
    obtain ⟨bound, hb⟩ := S.later_bounded a P hP hOn hret (liftList L (S.working a) R₀) T
    refine ⟨bound, fun R hR hitems hj ht hlater => ?_⟩
    obtain ⟨a', ⟨hOn', h1, h2, h3⟩, hj', ht'⟩ := hb (liftList L (S.working a) R) hR
      (fun e he => by
        change liftRequest L ((S.working a).items e) (R.items e) = liftRequest L ((S.working a).items e) (R₀.items e)
        rw [hitems e he]) hj ht
      (fun e he => later_lift L (W₀ := (S.working a).member e) (hlater e he))
    refine ⟨a', ⟨hOn', fun e he => ⟨pays_lift L (W₀ := (S.working a).member e)
      (R := R.member e) (h1 e he).1, later_pull L (h1 e he).2⟩, h2, fun hfit background => ?_⟩, hj', ht'⟩
    obtain ⟨hl, hf⟩ := h3 (fun e he => fits_lift L (W₀ := (S.working a).member e) (hfit e he))
      (fun e he => affine_background_lift L (W := (S.working a).member e) (background e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (S.working a).member e) (O := R.controls.ordinary) (hf e he)⟩

#print axioms affine_held_lift
#print axioms affine_background_lift
#print axioms affinePreparedAnswerData
#print axioms affinePreparedAnswerData_short
#print axioms affineScheduledInitialClass
#print axioms affineScheduledPreparedListAnswers

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
