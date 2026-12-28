import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-!
# Packet data of a scalar with its angular positive estimates

The calculus supplies each positive scalar with packet data: the fields of its complex
test laws, planned responses uniform on the full forward domains of their families, and
the angular positive estimates of that very datum and its complex continuation, for each
bound of the orders below one ceiling of the retained angles.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:46–77,110–122,128–134,197–205,494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One datum of the scalar carries the fields of its complex test laws, planned
responses uniform on full forward domains, and the angular positive estimates of this
datum and continuation for each bound of the orders.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:46–77,110–122,128–134,197–205,494–605`. -/
def AngularDatumLawWith (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
    CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
    AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound ∧
    FullForwardData D ∧ TargetAngularEstimatesUpTo C D continuation mark

/-- Some datum of the scalar, with a continuation, carries its complex test laws, uniform
planned responses and angular estimates (`AngularDatumLawWith`).
Source: `04-calculus.tex:46–77,110–122,197–205,494–605`. -/
def AngularDatumLaw (C : PacketCore Tag F n b) : Prop :=
  ∃ (D : PacketData C) (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag),
    AngularDatumLawWith C D continuation mark

/-- The datum of the angular estimates is a uniform datum law. -/
theorem AngularDatumLaw.uniform {C : PacketCore Tag F n b} (h : AngularDatumLaw C) :
    UniformDatumLaw C := by
  obtain ⟨D, continuation, _, starts, rebases, growth, full, _⟩ := h
  exact ⟨D, ⟨continuation⟩, starts, rebases, growth, full⟩

/-- The datum of the angular estimates is a complex datum law. -/
theorem AngularDatumLaw.law {C : PacketCore Tag F n b} (h : AngularDatumLaw C) :
    ComplexDatumLaw C :=
  h.uniform.law

#print axioms AngularDatumLawWith
#print axioms AngularDatumLaw
#print axioms AngularDatumLaw.uniform
#print axioms AngularDatumLaw.law

end Hilbert16.CleanRoom
