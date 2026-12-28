import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-!
# Complex test laws whose planned responses are uniform on full forward domains

For a fixed finite request the estimates of a packet hold with the controlled-family
uniformity, on the full forward domains, not only at individually selected target points.
Source: `04-calculus.tex:46–77,110–122`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

section Uniform

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The datum's plans use numerical rate and gap expressions. Every planned response to
a controlled family with common flag and Taylor controls has ready bounds on its prepared
regions at each ready column. Its source losses have the same numerical uniformity.
Source: `04-calculus.tex:46–77,110–122,229–231`. -/
def FullForwardData {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  (∀ R : PacketRequest m n k b, PlanRateGap (D.plan R).toQuantitativePacketPlan) ∧
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (D.plan R).working ι)
    (covers : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    Blueprint.FamilyCapControl A.test →
    Nonempty (OrdinaryTaylorControl A (D.plan R).working.taylorOrder) →
    ∃ far : RateThreshold m, CommonFar A far ∧
      ResponseAtTargets (D.planned_response R ι A covers rooms seed) far ∧
      ResponseSourceLosses (D.planned_response R ι A covers rooms seed)

/-- Every controlled family of a working request of the datum covers the datum's plan. -/
theorem FullForwardData.covers {C : PacketCore Tag F n b} {D : PacketData C}
    (h : FullForwardData D) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (D.plan R).working ι) : A.Covers (D.plan R).comparisons :=
  (h.1 R).covers A

/-- The complex test laws on the chosen datum, including its uniform
planned responses on the full forward domains of its families.
Source: `04-calculus.tex:46–77,110–122,210–241`. -/
def UniformDatumOn {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  Nonempty (RoomComplexPathSupply C D) ∧
    CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
    AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound ∧
    FullForwardData D

/-- The complex test laws of a core on one datum.
Source: `04-calculus.tex:46–77,110–122,210–241`. -/
def UniformDatumLaw (C : PacketCore Tag F n b) : Prop :=
  ∃ D : PacketData C, UniformDatumOn D

end Uniform

#print axioms FullForwardData
#print axioms FullForwardData.covers
#print axioms UniformDatumOn
#print axioms UniformDatumLaw

end Hilbert16.CleanRoom
