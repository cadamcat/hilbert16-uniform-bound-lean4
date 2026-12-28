import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedOldAngularEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
/-! # Differentiated cleanup on the selected old evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {P : PlannedPacketRequest C R} {ι : Type} {A : ControlledPacketTests F b P.working ι}
  {flags : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The actual removed child jets suffice to clean every planned
zero-prefix transition on exactly the evaluation carried by the response.
Source: `04-calculus.tex:101–109,494–537`. -/
theorem FlagPacketResponse.cleanup_of_negative_child_jets
    (O : FlagPacketResponse A flags) (cut : PlannedCuts P O)
    (H : RateThreshold m) (K : ℝ) (nonnegative : 0 ≤ K)
    (expressions : ∀ e ∈ H.comparisons, ∃ t ∈ O.family.threshold.comparisons, e.1 = t.1)
    (paid : ∀ i t (ht : t ∈ P.working.transitions), t.prefixValues = 0 →
      ∀ word ∈ P.working.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        (O.family.test i).workingAnchor ≤ z.re → H.Ready (O.family.test i).path z.re →
        ∑ a ∈ (P.truncation t ht).terms.filter (· < 0),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    Nonempty (CleanedZeroPrefixFamily P O.family O.evaluation) := by
  let response := sourceResponseOfBounds O.bounds
  have cuts : PlannedCuts P response := cut
  have bound := negativeCorrection_of_transitionChildJets P response H K paid
  exact ⟨cleanedZeroPrefixFamily_of_negative_correction P response cuts H K nonnegative expressions bound⟩

#print axioms FlagPacketResponse.cleanup_of_negative_child_jets

end Hilbert16.CleanRoom
