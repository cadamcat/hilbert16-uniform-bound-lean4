import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.RetestCommonFrameSeeds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # A common earlier request for a finite selection -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin s → FrameAtom C} {datum : DatumFamily Y}
  {R W : PacketRequest m n k b}

/-- The selected member requests and their refinements of a common working request. -/
structure MemberRequests (datum : DatumFamily Y) (W : PacketRequest m n k b) where
  requests : Fin s → PacketRequest m n k b
  fits : ∀ e, ((datum e).plan (requests e)).working.Refines W
  order : ∀ e, ((datum e).plan (requests e)).working.taylorOrder = W.taylorOrder

abbrev RequestSelection.memberRequests (Q : RequestSelection datum R) : MemberRequests datum Q.working :=
  ⟨Q.requests, Q.fits, Q.order⟩

namespace MemberRequests

variable (Q : MemberRequests datum W)

/-- The sum of the selected members' reserves pays each of them. -/
def commonReserve : ℝ := ∑ e, (datum e).familyReserve (Q.requests e)

theorem commonReserve_nonnegative : 0 ≤ Q.commonReserve :=
  Finset.sum_nonneg fun e _ => (datum e).familyReserve_nonnegative (Q.requests e)

/-- Enlarge the common backstep before asking for the selected history. -/
def referenceRequest : PacketRequest m n k b :=
  W.familyAdmission Q.commonReserve Q.commonReserve_nonnegative

theorem refines_referenceRequest : W.Refines Q.referenceRequest :=
  W.refines_familyAdmission Q.commonReserve_nonnegative

theorem pays_referenceRequest (pays : PaysFiniteRequest R W) : PaysFiniteRequest R Q.referenceRequest :=
  ⟨pays.refines.trans Q.refines_referenceRequest, pays.buffers, pays.safe, pays.collar⟩

/-- Each member's exact admission request is paid at the common earlier backstep. -/
theorem memberAdmissionFits (e : Fin s) :
    let datum := datum e
    let request := Q.requests e
    ((datum.plan request).working.familyAdmission (datum.familyReserve request)
      (datum.familyReserve_nonnegative request)).Refines Q.referenceRequest := by
  have reserve : (datum e).familyReserve (Q.requests e) ≤ Q.commonReserve :=
    Finset.single_le_sum (fun j _ => (datum j).familyReserve_nonnegative (Q.requests j)) (Finset.mem_univ e)
  obtain ⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
    small, large, domains⟩ := Q.fits e
  exact ⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor,
    add_le_add backstep reserve, small, large, domains⟩

/-- The selected charts carry the member restrictions of the common earlier family. -/
def CarriesReference {ι : Type} (B : ControlledPacketTests F b Q.referenceRequest ι) : Prop :=
  ∀ e, (datum e).carrier.Carries (B.weaken (Q.memberAdmissionFits e) (Q.order e))

/-- A member of the common earlier family is read by two literal restrictions. -/
theorem memberAdmitted {ι : Type} (B : ControlledPacketTests F b Q.referenceRequest ι)
    (angular : B.InAngularRooms) (e : Fin s)
    (carried : (datum e).carrier.Carries (B.weaken (Q.memberAdmissionFits e) (Q.order e))) :
    (datum e).Admits (Q.requests e)
      ((B.weaken Q.refines_referenceRequest rfl).weaken (Q.fits e) (Q.order e)) := by
  let datum := datum e
  let request := Q.requests e
  let reference := B.weaken (Q.memberAdmissionFits e) (Q.order e)
  let restrict := (datum.plan request).working.refines_familyAdmission (datum.familyReserve_nonnegative request)
  have exactTests (i : ι) : (((B.weaken Q.refines_referenceRequest rfl).weaken (Q.fits e) (Q.order e)).test i) =
      (reference.test i).weaken restrict := by
    change ((B.test i).weaken Q.refines_referenceRequest).weaken (Q.fits e) =
      ((B.test i).weaken (Q.memberAdmissionFits e)).weaken restrict
    rw [PacketTest.weaken_trans, PacketTest.weaken_trans]
  have angularRef : reference.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines (Q.memberAdmissionFits e) (fun _ => rfl) angular
  exact ⟨ControlledPacketTests.InAngularRooms.of_refines restrict exactTests angularRef,
    CarriedFamily.weaken carried restrict exactTests,
    ⟨datum.familyReserve_nonnegative request, ⟨⟨reference, ⟨angularRef, carried⟩, exactTests⟩⟩⟩⟩

#print axioms MemberRequests.pays_referenceRequest
#print axioms MemberRequests.memberAdmissionFits
#print axioms MemberRequests.memberAdmitted

end MemberRequests

/-- Read the simultaneous original replies on the common admitted family. -/
theorem RequestSelection.respond_on_reference (Q : RequestSelection datum R)
    (receipts : ∀ e, DatumReceipts (datum e)) {ι : Type}
    (B : ControlledPacketTests F b Q.memberRequests.referenceRequest ι)
    (angular : B.InAngularRooms) (carried : Q.memberRequests.CarriesReference B)
    (control : Nonempty (OrdinaryTaylorControl B Q.working.taylorOrder))
    (E : ∀ i, PacketFlagEvaluation C (B.test i)) :
    let A := B.weaken Q.memberRequests.refines_referenceRequest rfl
    let seed := fun e i => FrameAtom.commonFlagSeed (Y e)
      (weakenFlag (E i) Q.memberRequests.refines_referenceRequest)
    ∃ far, CommonFar A far ∧ JointResponse A Y seed far R (fun e => (datum e).uniform_forward_anchors.growthBound) := by
  intro A seed
  have covers (e : Fin s) : (A.weaken (Q.fits e) (Q.order e)).Covers ((datum e).plan (Q.requests e)).comparisons :=
    (receipts e).2.2.2.2.covers (Q.requests e) _
  have rooms (e : Fin s) : (datum e).familyRooms (Q.requests e) ι (A.weaken (Q.fits e) (Q.order e)) :=
    (datum e).familyRooms_angular (Q.requests e) ι _
      (Q.memberRequests.memberAdmitted B angular e (carried e)) (fun i => weakenFlag (seed e i) (Q.fits e))
  have taylor : Nonempty (OrdinaryTaylorControl A Q.working.taylorOrder) :=
    ordinaryTaylorControl_of_weaken Q.memberRequests.refines_referenceRequest (fun _ => rfl) control
  exact Q.respond ι A covers rooms seed (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) A.cap_control taylor

#print axioms RequestSelection.respond_on_reference

end Hilbert16.CleanRoom.JointGrowth
