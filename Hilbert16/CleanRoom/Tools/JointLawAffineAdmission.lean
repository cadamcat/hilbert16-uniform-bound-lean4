import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Tools.JointLawAffineOrders
import Hilbert16.CleanRoom.Tools.JointLawAffinePlans
import Hilbert16.CleanRoom.Tools.JointLawAffineResponse
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
/-! # Affine transport of a selected joint family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-- Pushing the input family to the old chart commutes with the restrictions of the member plans. -/
theorem pushControlled_weaken {P W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F c (pullRequest b c L W) ι)
    (fit : P.Refines W) (order : P.taylorOrder = W.taylorOrder) :
    pushControlled b c L (A.weaken (pullRequest_refines fit) order) =
      (pushControlled b c L A).weaken fit order := by
  rfl

variable {Tag : Type} {C : PacketCore Tag F n b}

/-- The affine continuation of a selected datum carries its exact plans, admissions and growth. -/
structure AffineDatumReceipt (D : PacketData C) where
  data : PacketData (affineCore b c L C)
  receipts : DatumReceipts data
  plans : data.plan = pullPlans b c L D.plan
  rooms : ∀ (R : PacketRequest m n k c) (Q : PacketRequest m n k b),
    pushRequest b c L R = Q → ∀ (ι : Type)
    (A : ControlledPacketTests F c (data.plan R).working ι)
    (B : ControlledPacketTests F c (pullRequest b c L (D.plan Q).working) ι),
    HEq A B → data.familyRooms R ι A → D.familyRooms Q ι (pushControlled b c L B)
  growth : ∀ R, data.uniform_forward_anchors.growthBound R =
    pulledGrowth c L R (D.uniform_forward_anchors.growthBound (pushRequest b c L R))

/-- Affine continuation applies to the selected datum of a frame member. -/
def AffineDatumReceipts : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}
    {C : PacketCore Tag F n b} (L : Space n ≃L[ℝ] Space n) (D : PacketData C),
    DatumReceipts D → Nonempty (AffineDatumReceipt (c := c) L D)

private theorem weaken_heq {R S W : PacketRequest m n k c} {ι : Type}
    (A : ControlledPacketTests F c W ι) (same : R = S)
    (fitR : R.Refines W) (fitS : S.Refines W)
    (orderR : R.taylorOrder = W.taylorOrder) (orderS : S.taylorOrder = W.taylorOrder) :
    HEq (A.weaken fitR orderR) (A.weaken fitS orderS) := by
  subst S
  rfl

/-- Once each selected datum has its affine continuation, the original finite selection supplies
the common working request and the ordered-pair response on every admitted family. -/
theorem affineJointLaw_of_datum (affine : AffineDatumReceipts) : AffineJointLaw := by
  intro Tag m n k s F b c C Y anchor L old
  obtain ⟨D, receipts, plans⟩ := old.select
  let out (e : Fin s) := Classical.choice (affine (c := c) L (D e) (receipts e))
  refine ⟨fun e => (out e).data, fun e => (out e).receipts, fun R => ?_⟩
  obtain ⟨S⟩ := plans (pushRequest b c L R)
  let W := pullRequest b c L S.working
  let Q e := pullRequest b c L (S.requests e)
  have align := affine_normal_selection (R := R) L S
  have plan (e : Fin s) : ((out e).data.plan (Q e)).working =
      pullRequest b c L ((D e).plan (S.requests e)).working := by
    rw [(out e).plans]
    change pullRequest b c L ((D e).plan (pushRequest b c L (Q e))).working = _
    rw [align e]
  have comparison (e : Fin s) : ((out e).data.plan (Q e)).comparisons =
      ((D e).plan (S.requests e)).comparisons := by
    rw [(out e).plans]
    change ((D e).plan (pushRequest b c L (Q e))).comparisons = _
    rw [align e]
  have fits (e : Fin s) : ((out e).data.plan (Q e)).working.Refines W :=
    (plan e).symm ▸ pullRequest_refines (S.fits e)
  have order (e : Fin s) : ((out e).data.plan (Q e)).working.taylorOrder = W.taylorOrder :=
    (plan e).symm ▸ S.order e
  have requested := refines_pull_push (b := b) (L := L) R
  have pays : PaysFiniteRequest R W :=
    ⟨requested.trans (pullRequest_refines S.refines), S.pays.buffers, S.pays.safe, S.pays.collar⟩
  refine ⟨W, Q, fits, order, pays,
    fun e => requested.trans (pullRequest_refines (S.asks e)),
    fun e => pullRequest_normal L (S.requests e) (S.normal e), ?_⟩
  intro ι A covers rooms seed lifts cutoffs caps taylor
  let B := pushControlled b c L A
  have cover (e : Fin s) : (B.weaken (S.fits e) (S.order e)).Covers ((D e).plan (S.requests e)).comparisons := by
    have h := covers e
    rw [comparison e] at h
    exact h
  have room (e : Fin s) : (D e).familyRooms (S.requests e) ι (B.weaken (S.fits e) (S.order e)) := by
    have h := (out e).rooms (Q e) (S.requests e) (align e) ι
      (A.weaken (fits e) (order e)) (A.weaken (pullRequest_refines (S.fits e)) (S.order e))
      (weaken_heq A (plan e) _ _ _ _) (rooms e)
    rw [pushControlled_weaken L] at h
    exact h
  obtain ⟨T⟩ := taylor
  have controlled := affinePushTaylorControl L A (Y anchor).core.firstBand (Y anchor).core.firstBand_zero _ T
  have cutoffAgreement : SeedCutoffAgreement (A := B) (Y := Y)
      (fun e i => pushFlagEvaluation b c L (seed e i)) := by
    intro e e' i q q' same
    exact cutoffs e e' i q q' (congrArg (affinePull b c L) same)
  obtain ⟨far, common, response⟩ := S.respond ι B cover room
    (fun e i => pushFlagEvaluation b c L (seed e i)) lifts cutoffAgreement caps ⟨controlled⟩
  obtain ⟨far', common', response'⟩ := pull_jointResponse (R := R) (A := A) (seed := seed) L anchor common response
  have growth : (fun e U => (out e).data.uniform_forward_anchors.growthBound U) =
      (fun e U => pulledGrowth c L U ((D e).uniform_forward_anchors.growthBound (pushRequest b c L U))) :=
    funext fun e => funext (out e).growth
  exact ⟨far', common', by rw [growth]; exact response'⟩

#print axioms pushControlled_weaken
#print axioms affineJointLaw_of_datum

end Hilbert16.CleanRoom.JointGrowth
