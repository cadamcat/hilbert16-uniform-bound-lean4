import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLog
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
/-!
# Terminal cutoff costs absorb every fixed exponential

At the last level the leading child is no later than the terminal node.
The supported cutoff log-cost therefore absorbs any fixed multiple of the
terminal reference logarithm, including the retained secondary cosine.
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

/-- One threshold pays every original terminal cutoff source uniformly. -/
theorem exists_terminal_cutoff_exponential_cost (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    (L B : ℝ) (hL : 0 ≤ L) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ z, z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (L * (A.test i).path.referenceLog p z.re + B) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, hbase, _, hlog⟩ := exists_supported_cutoff_log_threshold G Q
  obtain ⟨base', K, hK, hbase', hcosine⟩ := exists_secondary_cosine_threshold base Q
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine a (2 * (A.commonBound + 1))
    (L + (Q.bufferPower : ℝ))
    (B + (R.taylorOrder + 2 : ℝ) * A.commonBound + 1 +
      (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision)
    (Q.bufferPower + 5) ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold base' T
  refine ⟨far, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmechanism z hz hready hnonzero
  obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  have hband := (G.packet i sign).source_in_band q hnonzero
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog child z.re at hfT
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re
  let H := -1 - (Q.bufferPower : ℝ) * (f + Real.log K)
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hH : H ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp only [H]
    linarith
  have hleading := hlog i sign q r child z hz hready0 hnonzero hr hrj hjchild hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
    exact mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hscalar := hT f hfT
  have hlogcost : L * f + B ≤ Real.log G.sourcePrecision + g + H := by
    dsimp only [H]
    linarith
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (L * f + B) ≤ G.sourcePrecision *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (L * f + B) ≤ G.sourcePrecision * Real.exp g
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log G.sourcePrecision_positive]
    | some l =>
      have hcos := hcosine i sign ((G.packet i sign).sourceBand q) r child l z hband hready'
        hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp (L * f + B) ≤ G.sourcePrecision * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = G.sourcePrecision * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log G.sourcePrecision_positive]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) G.sourcePrecision_positive.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos (L * f + B)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left G.sourcePrecision_positive).mp hproduct).le
  have horder := referenceLog_antitone_of_enlarged_ready base'
    (zero_le_one.trans hT1) hready
  have hchildp : child ≤ p := by
    have hc := child.isLt
    change child.val ≤ p.val
    omega
  calc
    Real.exp (L * (A.test i).path.referenceLog p z.re + B) ≤
        Real.exp (L * f + B) :=
      Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left (horder hchildp) hL
        change L * (A.test i).path.referenceLog p z.re + B ≤
          L * (A.test i).path.referenceLog child z.re + B
        linarith)
    _ ≤ ((G.packet i sign).source q).cost z :=
      hbaseline.trans ((mul_le_mul_of_nonneg_right
        (G.source_cost i sign q) hbasenonneg).trans hcost)

end Hilbert16.PackageProofs.TerminalIsolation
