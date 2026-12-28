import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Finite request preparation for complex continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Include the datum's identifying jets before choosing a controlled family.
All angular controls of the requested calculation are retained.
Source: 04-calculus.tex:34–77,223–241. -/
def complexSupplyPreparation {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with jetOrder := max R.jetOrder D.coherenceOrder }

/-- Planning the prepared request supplies the finite controls of complex
continuation; only the continuation of the families remains to construct.
Source: 04-calculus.tex:34–77,223–241. -/
theorem complexSupplyPreparation_spec {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) :
    R.Refines (D.plan (complexSupplyPreparation D R)).working ∧
    (D.plan (complexSupplyPreparation D R)).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers,
      p ∈ (D.plan (complexSupplyPreparation D R)).working.angularBufferPowers) ∧
    (D.plan (complexSupplyPreparation D R)).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤
      (D.plan (complexSupplyPreparation D R)).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan (complexSupplyPreparation D R)).working.jetOrder := by
  rcases (D.plan (complexSupplyPreparation D R)).refines with
    ⟨hlabels, hjoins, hwords, huses, hweight, hepsilon, htransitions,
      hnormalizations, hjet, hrest⟩
  exact ⟨⟨hlabels, hjoins, hwords, huses, hweight, hepsilon, htransitions,
      hnormalizations, (Nat.le_max_left _ _).trans hjet, hrest⟩,
    D.availability.initial_joins (complexSupplyPreparation D R),
    (D.plan (complexSupplyPreparation D R)).buffer_requests,
    (D.plan (complexSupplyPreparation D R)).safe_interval,
    (D.plan (complexSupplyPreparation D R)).collar_window,
    (Nat.le_max_right _ _).trans hjet⟩

end Hilbert16.InversePackets.DatumEstimates
