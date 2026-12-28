import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSourceCost
/-!
# Normalization estimates for individual supported sources

The logarithmic multiplier bound retains half of every original source
precision. The full-band source is then zero outside the coupled domain.
Source: 03-separation.tex:174–205,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A half-precision loss bound gives the actual multiplied-source estimate. -/
theorem normalized_source_estimate (G : CoupledFamily A E p ell)
    (far : CoupledFarThreshold G) (lf : Fin k) (a : ℝ)
    (hnorm : ∀ i sign (q : Fin (G.packet i sign).sourceCount) z,
      z ∈ coupledDomain (A.test i).geometry sign p →
      far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
      logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
        G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z)
    (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hready : far.threshold.Ready (A.test i).path z.re)
    (hnonzero : ((G.packet i sign).source q).value z ≠ 0) :
    ‖terminalNormalizer (A.test i).path lf a z * ((G.packet i sign).source q).value z‖ ≤
      ((G.packet i sign).source q).prefactor * Real.exp
        (-(((G.packet i sign).source q).precision / 2) * ((G.packet i sign).source q).cost z) := by
  have hN := hnorm i sign q z hz hready hnonzero
  have hpacket := far.packet_ready i z.re hready
  have hband := (G.packet i sign).source_in_band q hnonzero
  have hcost := ((G.packet i sign).source q).cost_positive z hband hpacket hnonzero
  have hsource := ((G.packet i sign).source q).estimate z hband hpacket
  have hlognorm : ‖terminalNormalizer (A.test i).path lf a z‖ ≤
      Real.exp (logPlusNorm (terminalNormalizer (A.test i).path lf a z)) := by
    unfold logPlusNorm
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact le_max_right _ _
  have hN' := hlognorm.trans (Real.exp_le_exp.mpr hN)
  rw [norm_mul]
  calc
    _ ≤ Real.exp ((G.sourcePrecision / 2) *
          ((G.packet i sign).source q).cost z) *
        (((G.packet i sign).source q).prefactor *
          Real.exp (-((G.packet i sign).source q).precision *
            ((G.packet i sign).source q).cost z)) :=
      mul_le_mul hN' hsource (norm_nonneg _) (Real.exp_pos _).le
    _ = ((G.packet i sign).source q).prefactor * Real.exp
        ((-((G.packet i sign).source q).precision + G.sourcePrecision / 2) *
          ((G.packet i sign).source q).cost z) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ ((G.packet i sign).source q).prefactor * Real.exp
        (-(((G.packet i sign).source q).precision / 2) *
          ((G.packet i sign).source q).cost z) := by
      apply mul_le_mul_of_nonneg_left _
        ((G.packet i sign).source q).prefactor_positive.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hcost.le
      linarith [G.source_precision i sign q]


end Hilbert16.PackageProofs.TerminalIsolation
