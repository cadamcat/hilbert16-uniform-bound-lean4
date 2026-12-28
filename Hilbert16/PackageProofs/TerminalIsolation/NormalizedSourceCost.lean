import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedCutoffCost
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedJoinCost
/-!
# One terminal normalization threshold for all original sources

The cutoff estimate and the vanishing old-join error use one permitted
threshold. The source mechanism, support and cost are those of the original
coupled family on its entire coupled domain.
Source: 03-separation.tex:379–411,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Every original active source pays the same fixed multiplier at one threshold. -/
theorem exists_normalizer_log_le_source_cost (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a eta : ℝ) (heta : 0 < eta) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) z,
        z ∈ coupledDomain (A.test i).geometry sign p →
        far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
        logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
          eta * ((G.packet i sign).source q).cost z := by
  obtain ⟨cutoffFar, hcutoffFar, hcutoff⟩ :=
    exists_normalizer_log_le_cutoff_source_cost G Q last hlf a eta heta
  let delta := eta * G.sourcePrecision / (|a| + 1)
  have hdelta : 0 < delta :=
    div_pos (mul_pos heta G.sourcePrecision_positive) (by positivity)
  obtain ⟨far, hfar, hsmall⟩ := exists_coupled_threshold_error_and_height cutoffFar hdelta
  refine ⟨far, fun i u h => hcutoffFar i u (hfar i u h), ?_⟩
  intro i sign q z hz hready hnonzero
  cases hmechanism : ((G.packet i sign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    exact hcutoff i sign q rule r hrj hr hbefore cosineNode hlater hmechanism z hz
      (hfar i z.re hready) hnonzero
  | join j hj =>
    have hband := (G.packet i sign).source_in_band q hnonzero
    have hstart := path_start_lt_of_band_mem (A.test i).geometry hband
    have herr := (hsmall i z.re hready ((A.test i).geometry.commonStart_lt_of_mem_room hband)).1
    have hproduct : |a| * (A.test i).geometry.error.value z.re ≤
        eta * G.sourcePrecision := by
      have hbound := (le_div_iff₀ (show 0 < |a| + 1 by positivity)).mp herr
      have he0 := (A.test i).geometry.error.nonnegative z.re
      nlinarith
    have hcoefficient : |a| * (A.test i).geometry.error.value z.re /
        G.sourcePrecision ≤ eta := (div_le_iff₀ G.sourcePrecision_positive).mpr hproduct
    have hcost := ((G.packet i sign).source q).cost_positive z hband
      (far.packet_ready i z.re hready) hnonzero
    exact (normalizer_log_le_join_source_cost G hlf a i sign q j hj hmechanism z
      (far.packet_ready i z.re hready) hnonzero).trans
      (mul_le_mul_of_nonneg_right hcoefficient hcost.le)

end Hilbert16.PackageProofs.TerminalIsolation
