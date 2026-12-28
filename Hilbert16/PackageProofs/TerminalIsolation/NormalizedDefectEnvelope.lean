import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSourceCost
import Hilbert16.PackageProofs.TerminalIsolation.SourceMultiplier
import Hilbert16.Separation.RateDefects
/-!
# An integrable envelope for the actual normalized terminal defect

The last multiplier spends half of each original source precision. The
common spare-cost envelope then bounds every normalized source, and the
retained finite source count bounds their actual sum on the full domain.
Source: 03-separation.tex:337–377,379–411,450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A common permitted threshold and amplitude are chosen before the member,
lateral side or point. The same threshold retains the multiplier estimate. -/
theorem exists_terminal_normalized_defect_envelope (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ) :
    ∃ far : CoupledFarThreshold G, ∃ M : ℝ, 0 < M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i sign (q : Fin (G.packet i sign).sourceCount) z,
        z ∈ coupledDomain (A.test i).geometry sign p →
        far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
        logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
          G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) ∧
      ∀ i z, z ∈ fullCoupledDomain (A.test i).geometry p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue G i lf a) z‖ ≤
          M * Real.exp (-z.re) := by
  obtain ⟨S⟩ := Packages.separation_source_envelope G Q
  obtain ⟨base, hbase, hnorm⟩ := exists_normalizer_log_le_source_cost G Q last hlf a
    (G.sourcePrecision / 2) (div_pos G.sourcePrecision_positive zero_lt_two)
  let threshold : RateThreshold m :=
    ⟨base.threshold.comparisons ++ S.far.threshold.comparisons⟩
  have hbaseReady {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_left _ he)
  have henvReady {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      S.far.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_right _ he)
  let far : CoupledFarThreshold G := {
    threshold := threshold
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact base.expressions e he
      · exact S.far.expressions e he
    packet_ready := fun i u h => base.packet_ready i u (hbaseReady h) }
  let M := ((G.sourceCount : ℝ) + 1) * G.commonBound * S.amplitude
  have hM : 0 < M := mul_pos
    (mul_pos (by positivity) G.commonBound_positive) S.amplitude_positive
  refine ⟨far, M, hM, fun i u h => hbase i u (hbaseReady h),
    fun i sign q z hz h hnz => hnorm i sign q z hz (hbaseReady h) hnz, ?_⟩
  rintro i z ⟨sign, hz⟩ hw hready
  have hpacket := far.packet_ready i z.re hready
  have hterm (q : Fin (G.packet i sign).sourceCount) :
      ‖((G.packet i sign).source q).value z * terminalNormalizer (A.test i).path lf a z‖ ≤
        (G.commonBound * S.amplitude) * Real.exp (-z.re) := by
    by_cases hnz : ((G.packet i sign).source q).value z = 0
    · rw [hnz, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg G.commonBound_positive.le S.amplitude_positive.le)
        (Real.exp_pos _).le
    · have hcost := ((G.packet i sign).source q).cost_positive z
        ((G.packet i sign).source_in_band q hnz) hpacket hnz
      have hest := normalized_source_estimate G base lf a hnorm i sign q hz
        (hbaseReady hready) hnz
      have hprecision :
          -(((G.packet i sign).source q).precision / 2) * ((G.packet i sign).source q).cost z ≤
            -(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z := by
        apply mul_le_mul_of_nonneg_right _ hcost.le
        linarith [G.source_precision i sign q]
      have hexp := (Real.exp_le_exp.mpr hprecision).trans
        (S.spare_cost i sign q z hz (henvReady hready) hnz)
      calc
        _ = ‖terminalNormalizer (A.test i).path lf a z * ((G.packet i sign).source q).value z‖ := by
          rw [mul_comm]
        _ ≤ ((G.packet i sign).source q).prefactor * Real.exp
            (-(((G.packet i sign).source q).precision / 2) * ((G.packet i sign).source q).cost z) := hest
        _ ≤ G.commonBound * (S.amplitude * Real.exp (-z.re)) :=
          mul_le_mul (G.source_prefactor i sign q) hexp (Real.exp_pos _).le G.commonBound_positive.le
        _ = _ := by ring
  rw [terminalNormalizedFull_defect G Q i sign lf a hz ⟨hw, hpacket⟩]
  calc
    _ ≤ ∑ q, ‖((G.packet i sign).source q).value z * terminalNormalizer (A.test i).path lf a z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount,
        (G.commonBound * S.amplitude) * Real.exp (-z.re) :=
      Finset.sum_le_sum (fun q _ => hterm q)
    _ = ((G.packet i sign).sourceCount : ℝ) *
        (G.commonBound * S.amplitude) * Real.exp (-z.re) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ M * Real.exp (-z.re) := by
      have hcount : ((G.packet i sign).sourceCount : ℝ) ≤ (G.sourceCount : ℝ) + 1 :=
        (Nat.cast_le.mpr (G.source_count i sign)).trans (by linarith)
      dsimp [M]
      exact (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcount
          (mul_nonneg (mul_nonneg G.commonBound_positive.le S.amplitude_positive.le)
            (Real.exp_pos (-z.re)).le))

end Hilbert16.PackageProofs.TerminalIsolation
