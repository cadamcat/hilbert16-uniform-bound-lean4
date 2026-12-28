import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizerBounds
/-!
# The last-coordinate multiplier on old join sources

The same holomorphic multiplier is controlled by the original source cost
on every active old join. The source, its support and its precision remain
those of the given coupled family.
Source: 03-separation.tex:197–202,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The actual old join source pays the logarithmic size of the multiplier. -/
theorem normalizer_log_le_join_source_cost (G : CoupledFamily A E p ell)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ)
    (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount)
    (j : Fin m) (hj : j < (G.packet i sign).sourceBand q)
    (hmechanism : ((G.packet i sign).source q).mechanism = .join j hj)
    (z : ℂ) (hready : G.bounds.threshold.Ready (A.test i).path z.re)
    (hnonzero : ((G.packet i sign).source q).value z ≠ 0) :
    logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
      |a| * (A.test i).geometry.error.value z.re / G.sourcePrecision *
        ((G.packet i sign).source q).cost z := by
  have hband := (G.packet i sign).source_in_band q hnonzero
  have hregion := ((G.packet i sign).source q).support
    (show z ∈ Function.support ((G.packet i sign).source q).value from hnonzero)
  rw [hmechanism] at hregion
  change z ∈ ((A.test i).geometry.room sign j).collar at hregion
  have hjp : j < p := hj.trans_le ((G.packet i sign).sourceBand_le q)
  have hJ : 0 ≤ (A.test i).path.joinCost j z.re := by
    unfold FreePath.joinCost
    exact div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re hregion.1.1).le
  have hcost := ((G.packet i sign).source q).cost_comparison z hband hready hnonzero
  rw [hmechanism] at hcost
  simp only [SourceMechanism.baseline] at hcost
  have hcost' : G.sourcePrecision * (A.test i).path.joinCost j z.re ≤
      ((G.packet i sign).source q).cost z :=
    (mul_le_mul_of_nonneg_right (G.source_cost i sign q) hJ).trans hcost
  have hJcost : (A.test i).path.joinCost j z.re ≤
      ((G.packet i sign).source q).cost z / G.sourcePrecision :=
    (le_div_iff₀ G.sourcePrecision_positive).mpr (by simpa only [mul_comm] using hcost')
  calc
    logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
        |a| * |(((A.test i).geometry.determination sign j).scale p z).re| := by
      rw [terminalNormalizer_eq_band (A.test i).geometry hlf a sign j hregion.1]
      exact exponential_logPlusNorm a _
    _ ≤ |a| * ((A.test i).geometry.error.value z.re * (A.test i).path.joinCost j z.re) :=
      mul_le_mul_of_nonneg_left
        ((A.test i).geometry.later_join_cost sign j p z hjp hregion) (abs_nonneg a)
    _ ≤ |a| * ((A.test i).geometry.error.value z.re *
        (((G.packet i sign).source q).cost z / G.sourcePrecision)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJcost
        ((A.test i).geometry.error.nonnegative _)) (abs_nonneg a)
    _ = _ := by ring

end Hilbert16.PackageProofs.TerminalIsolation
