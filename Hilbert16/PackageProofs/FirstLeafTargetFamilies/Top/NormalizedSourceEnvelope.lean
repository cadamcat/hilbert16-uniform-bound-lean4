import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSources
/-!
# A common envelope for the actual normalized sources

Half the old source precision bounds each normalized source by the original
spare-cost envelope. The finite source count bounds their actual sum.
Source: 03-separation.tex:174–205,765–794,1128–1147,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The original envelope controls the actual normalized sources and their sum,
with one constant before the member, sign, source index or point varies. -/
theorem leaf_normalized_source_envelope (G : CoupledFamily A E p ell)
    (Env : CoupledSourceEnvelope G) (far : CoupledFarThreshold G)
    (source : ∀ i sign (q : Fin (G.packet i sign).sourceCount),
      PacketSource (E i) sign ((G.packet i sign).sourceBand q) far.threshold)
    (active : ∀ i sign q z, (source i sign q).value z ≠ 0 →
      ((G.packet i sign).source q).value z ≠ 0)
    (cost : ∀ i sign q, (source i sign q).cost = ((G.packet i sign).source q).cost)
    (precision : ∀ i sign q, G.sourcePrecision / 2 ≤ (source i sign q).precision)
    (prefactor : ∀ i sign q, (source i sign q).prefactor ≤ G.commonBound) :
    ∀ i sign z, z ∈ coupledDomain (A.test i).geometry sign p →
      far.threshold.Ready (A.test i).path z.re → Env.far.threshold.Ready (A.test i).path z.re →
      (∀ q, (source i sign q).value z ≠ 0 →
        Real.exp (Env.costConstant * Real.exp z.re) ≤ (source i sign q).cost z) ∧
      (∀ q, ‖(source i sign q).value z‖ ≤ (G.commonBound * Env.amplitude) * Real.exp (-z.re)) ∧
      ‖∑ q, (source i sign q).value z‖ ≤
        (((G.sourceCount : ℝ) + 1) * G.commonBound * Env.amplitude) * Real.exp (-z.re) := by
  intro i sign z hz hfar henv
  have hterm (q : Fin (G.packet i sign).sourceCount) :
      ‖(source i sign q).value z‖ ≤ (G.commonBound * Env.amplitude) * Real.exp (-z.re) := by
    by_cases hnz : (source i sign q).value z = 0
    · rw [hnz, norm_zero]
      exact mul_nonneg (mul_nonneg G.commonBound_positive.le Env.amplitude_positive.le)
        (Real.exp_pos _).le
    · have hold := active i sign q z hnz
      have hband := (G.packet i sign).source_in_band q hold
      have hpositive := ((G.packet i sign).source q).cost_positive z hband
        (far.packet_ready i z.re hfar) hold
      have hestimate := (source i sign q).estimate z hband hfar
      rw [cost i sign q] at hestimate
      have hpower : -(source i sign q).precision * ((G.packet i sign).source q).cost z ≤
          -(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z :=
        mul_le_mul_of_nonneg_right (neg_le_neg (precision i sign q)) hpositive.le
      have hexp := (Real.exp_le_exp.mpr hpower).trans (Env.spare_cost i sign q z hz henv hold)
      calc
        _ ≤ (source i sign q).prefactor * Real.exp
            (-(source i sign q).precision * ((G.packet i sign).source q).cost z) := hestimate
        _ ≤ G.commonBound * (Env.amplitude * Real.exp (-z.re)) :=
          mul_le_mul (prefactor i sign q) hexp (Real.exp_pos _).le G.commonBound_positive.le
        _ = _ := by ring
  refine ⟨?_, hterm, ?_⟩
  · intro q hnz
    rw [cost i sign q]
    exact Env.double_exponential i sign q z hz henv (active i sign q z hnz)
  · calc
      _ ≤ ∑ q, ‖(source i sign q).value z‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount,
          (G.commonBound * Env.amplitude) * Real.exp (-z.re) :=
        Finset.sum_le_sum (fun q _ => hterm q)
      _ = ((G.packet i sign).sourceCount : ℝ) *
          (G.commonBound * Env.amplitude) * Real.exp (-z.re) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ (((G.sourceCount : ℝ) + 1) * G.commonBound * Env.amplitude) * Real.exp (-z.re) := by
        have hc : ((G.packet i sign).sourceCount : ℝ) ≤ (G.sourceCount : ℝ) + 1 :=
          (Nat.cast_le.mpr (G.source_count i sign)).trans (by linarith)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc
          (mul_nonneg (mul_nonneg G.commonBound_positive.le Env.amplitude_positive.le)
            (Real.exp_pos (-z.re)).le)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
