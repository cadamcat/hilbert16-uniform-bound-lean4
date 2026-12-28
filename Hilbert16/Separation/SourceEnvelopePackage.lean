import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.JoinEnvelope
/-!
The common integrable source envelope for the supported cutoff and
selected-join mechanisms in §3, lines 379–411 and 765–794.
-/

open Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The actual permitted source mechanisms have one common
double-exponential cost and an integrable spare-cost envelope. -/
theorem separation_source_envelope_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) : Nonempty (CoupledSourceEnvelope G) := by
  obtain ⟨cutoff, _, hcutoff⟩ := exists_cutoffSource_double_exponential_threshold G Q
  obtain ⟨join, hjoin⟩ := exists_joinSource_double_exponential_threshold G Q
  let threshold : RateThreshold m :=
    ⟨cutoff.threshold.comparisons ++ join.threshold.comparisons⟩
  have hleft {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      cutoff.threshold.Ready (A.test i).path u := by
    intro e he
    exact h e (List.mem_append_left _ he)
  have hright {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      join.threshold.Ready (A.test i).path u := by
    intro e he
    exact h e (List.mem_append_right _ he)
  let far : CoupledFarThreshold G := {
    threshold := threshold
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact cutoff.expressions e he
      · exact join.expressions e he
    packet_ready := fun i u h => cutoff.packet_ready i u (hleft h) }
  apply coupledSourceEnvelope_of_double_exponential G far (1 / 2) (by norm_num)
  intro i sign q z hz hready hnonzero
  cases hmechanism : ((G.packet i sign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    have hcost := hcutoff i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
      z hz (hleft hready) hnonzero
    exact (Real.exp_le_exp.mpr (by linarith [Real.exp_pos z.re])).trans hcost
  | join j hj =>
    exact hjoin i sign q j hj hmechanism z (hright hready) hnonzero

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.separation_source_envelope_proof
