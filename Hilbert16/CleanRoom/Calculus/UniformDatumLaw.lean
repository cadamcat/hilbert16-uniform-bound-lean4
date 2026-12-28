import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Forgetting the uniform estimates on a tested core -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A uniform datum law is a complex datum law. -/
theorem UniformDatumLaw.law {C : PacketCore Tag F n b} (h : UniformDatumLaw C) :
    ComplexDatumLaw C := by
  obtain ⟨D, supply, starts, rebases, growth, _⟩ := h
  exact ⟨D, supply, starts, rebases, growth⟩

#print axioms UniformDatumLaw.law

end Hilbert16.CleanRoom
