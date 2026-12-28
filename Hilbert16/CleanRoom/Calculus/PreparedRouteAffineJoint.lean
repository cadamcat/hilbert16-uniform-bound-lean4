import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.AffineStarts
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineReserve
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAffineAdmission
import Hilbert16.CleanRoom.Tools.JointLawAffineCalculate
import Hilbert16.CleanRoom.Tools.JointLawAffineForward
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineOrders
import Hilbert16.CleanRoom.Tools.JointLawAffineResponse
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.CarriedFamilies
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared joint law under an affine ordinary change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.AffineListed (inAngularRooms_push)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C}
  (L : Space n ≃L[ℝ] Space n)

private theorem affineDatumReceipt_actual {K : PacketCore Tag F n b}
    (D : PacketData K) (receipts : DatumReceipts D) :
    DatumReceipts (pullDatum b c L (⟨K, D⟩ : AffineDatumSource Tag F n b)) := by
  let source : AffineDatumSource Tag F n b := ⟨K, D⟩
  obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := receipts
  exact ⟨affine_datum_complexSupply c L source path,
    Calculation.Affine.datum_starts c L source cuts,
    pull_datum_rebase_with_domains b c L source rebase,
    Calculation.Affine.datum_growth c L source growth,
    fullForwardDatum_affine L source full⟩

private theorem affine_room_at {K : PacketCore Tag F n b} (D : PacketData K)
    {Q : PacketRequest m n k c} {R W : PacketRequest m n k b} (aligned : pushRequest b c L Q = R)
    {ι : Type} (A : ControlledPacketTests F c (pullRequest b c L W) ι)
    (fit : ((D.plan R).working).Refines W) (order : (D.plan R).working.taylorOrder = W.taylorOrder)
    (newFit : (pullPlans b c L D.plan Q).working.Refines (pullRequest b c L W))
    (newOrder : (pullPlans b c L D.plan Q).working.taylorOrder = (pullRequest b c L W).taylorOrder)
    (room : (pullDatum b c L (⟨K, D⟩ : AffineDatumSource Tag F n b)).familyRooms Q ι
      (A.weaken newFit newOrder)) :
    D.familyRooms R ι ((pushControlled b c L A).weaken fit order) := by
  subst R
  rw [← pushControlled_weaken L A fit order]
  exact room

set_option maxHeartbeats 1000000 in
/-- The selected normal requests keep their plans, and the same earlier
reserve serves the common affine family.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,95–127,223–241,1121–1133`. -/
theorem PreparedJointLaw.affine (anchor : Fin v) (old : PreparedJointLaw C Y) :
    PreparedJointLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) := by
  obtain ⟨D, receipts, plans⟩ := old
  let out (e : Fin v) := pullDatum b c L (⟨(Y e).core, D e⟩ : AffineDatumSource Tag F n b)
  refine ⟨out, fun e => affineDatumReceipt_actual L (D e) (receipts e), fun R => ?_⟩
  obtain ⟨W₀, Q₀, reserve, nonnegative, fit₀, order₀, pays₀, asks₀, normal₀, respond⟩ :=
    plans (pushRequest b c L R)
  let W := pullRequest b c L W₀
  let Q e := pullRequest b c L (Q₀ e)
  have align (e : Fin v) : pushRequest b c L (Q e) = Q₀ e :=
    push_pull_normal (c := c) L (Q₀ e) (normal₀ e).1 (normal₀ e).2
  have plan (e : Fin v) : ((out e).plan (Q e)).working =
      pullRequest b c L ((D e).plan (Q₀ e)).working := by
    change pullRequest b c L ((D e).plan (pushRequest b c L (Q e))).working = _
    rw [align e]
  have comparison (e : Fin v) : ((out e).plan (Q e)).comparisons =
      ((D e).plan (Q₀ e)).comparisons := by
    change ((D e).plan (pushRequest b c L (Q e))).comparisons = _
    rw [align e]
  have fits (e : Fin v) : ((out e).plan (Q e)).working.Refines W :=
    (plan e).symm ▸ pullRequest_refines (fit₀ e)
  have order (e : Fin v) : ((out e).plan (Q e)).working.taylorOrder = W.taylorOrder :=
    (plan e).symm ▸ order₀ e
  have requested := refines_pull_push (b := b) (L := L) R
  have pays : PaysFiniteRequest R W :=
    ⟨requested.trans (pullRequest_refines pays₀.refines), pays₀.buffers, pays₀.safe, pays₀.collar⟩
  refine ⟨W, Q, reserve, nonnegative, fits, order, pays,
    fun e => requested.trans (pullRequest_refines (asks₀ e)),
    fun e => pullRequest_normal L (Q₀ e) (normal₀ e), ?_⟩
  intro ι reference angular carried A covers rooms seed lifts cutoffs caps taylor
  let oldReference := pushControlled b c L (W := replyReferenceRequest W₀ reserve nonnegative) reference
  let B := pushControlled b c L A
  have oldAngular : oldReference.InAngularRooms := inAngularRooms_push L angular
  have oldCarried (e : Fin v) : (D e).carrier.Carries oldReference :=
    FamilyCarrier.Carries.push (carried e)
  have cover (e : Fin v) : (B.weaken (fit₀ e) (order₀ e)).Covers ((D e).plan (Q₀ e)).comparisons := by
    have h := covers e
    rw [comparison e] at h
    exact h
  have room (e : Fin v) : (D e).familyRooms (Q₀ e) ι (B.weaken (fit₀ e) (order₀ e)) := by
    exact affine_room_at L (D e) (align e) A (fit₀ e) (order₀ e) (fits e) (order e) (rooms e)
  obtain ⟨T⟩ := taylor
  have controlled := affinePushTaylorControl L A (Y anchor).core.firstBand (Y anchor).core.firstBand_zero _ T
  have cutoffAgreement : SeedCutoffAgreement (A := B) (Y := Y)
      (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L (seed e i)) := by
    intro e e' i q q' same
    exact cutoffs e e' i q q' (congrArg (affinePull b c L) same)
  obtain ⟨far, common, response⟩ := respond ι oldReference oldAngular oldCarried cover room
    (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L (seed e i))
    lifts cutoffAgreement caps ⟨controlled⟩
  exact pull_jointResponse (R := R) (A := A) (seed := seed) L anchor common response

#print axioms PreparedJointLaw.affine

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
