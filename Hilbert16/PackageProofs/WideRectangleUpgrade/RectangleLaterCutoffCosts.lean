import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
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
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleLaterCutoffLogs
/-!
The inward logarithmic buffer pays the secondary cosine and fixed source
precision with half the cutoff logarithm. The remaining half preserves a
fixed exponential of its real reference value on the preceding tube.
Source: §3, lines 998–1007.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual later-child cutoff cost retains a fixed exponential of
its reference logarithm, including its optional secondary cosine. -/
theorem exists_later_cutoffSource_exponential_reference_bound
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    {W : ℝ} (hW : 0 < W) :
    ∃ c : ℝ, 0 < c ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (c * (A.test i).path.referenceLog r z.re) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨logFar, _, _, hlog⟩ := exists_supported_cutoff_log_threshold G Q
  obtain ⟨cosineFar, K, hK, hcombinedReady, hcosine⟩ :=
    exists_secondary_cosine_threshold (combineCoupledFarThreshold base logFar) Q
  obtain ⟨c, hc, fractionFar, M, hM, hM64, hcosineReady, hfraction⟩ :=
    exists_later_child_log_reference_threshold cosineFar hW
  let H : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  obtain ⟨T, hT, hscalar⟩ := exists_exp_div_pow_ge_affine (a / 2)
    (2 * (A.commonBound + 1)) (Q.bufferPower : ℝ)
    (H / 2 + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision)
    (Q.bufferPower + 5) (half_pos ha) (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold fractionFar T
  refine ⟨c / 2, half_pos hc, far, M, hM, hM64, fun i u h =>
    (combineCoupledFarThreshold_ready
      (hcombinedReady i u (hcosineReady i u (raiseComparisonThreshold_ready_base h)))).1, ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hready hslope hheight hactive
  have hreadyFraction := raiseComparisonThreshold_ready_base hready
  have hreadyCosine := hcosineReady i z.re hreadyFraction
  have hreadyLog := (combineCoupledFarThreshold_ready
    (hcombinedReady i z.re hreadyCosine)).2
  have hband := (G.packet i sign).source_in_band q hactive
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign
    ((G.packet i sign).sourceBand q)).logarithm r z).re
  let loss := -1 - (Q.bufferPower : ℝ) * (f + Real.log K)
  have hfT : T ≤ f := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
    have h := raiseComparisonThreshold_level hready he
    rwa [hexpr] at h
  have hf1 : 1 ≤ f := hT.trans hfT
  have hloss : loss ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hf1, hlogK])
    dsimp only [loss]
    linarith only [hproduct]
  have hleading := hlog i sign q r child z hz hreadyLog hactive hr hrj hjchild
    hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith only [hf1]) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) - H ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hpay : (Q.bufferPower : ℝ) * f +
      (H / 2 + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision) ≤
      (a * Real.exp f / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5))) / 2 := by
    convert hscalar f hfT using 1
    ring
  have hfraction' := hfraction i sign hp ((G.packet i sign).sourceBand q) r child z
    ((G.packet i sign).sourceBand_le q) hpchild hr hpositive hchildbefore hband
    hreadyFraction hslope hheight
  have hlogcost : c / 2 * (A.test i).path.referenceLog r z.re ≤
      Real.log G.sourcePrecision + g + loss := by
    change c * (A.test i).path.referenceLog r z.re ≤ g at hfraction'
    dsimp only [loss]
    nlinarith only [hfraction', hloglower, hpay]
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hactive
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (c / 2 * (A.test i).path.referenceLog r z.re) ≤
      G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change _ ≤ G.sourcePrecision * Real.exp g
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g) :=
          Real.exp_le_exp.mpr (by linarith only [hlogcost, hloss])
        _ = _ := by rw [Real.exp_add, Real.exp_log G.sourcePrecision_positive]
    | some l =>
      have hcos := hcosine i sign ((G.packet i sign).sourceBand q) r child l z hband
        hreadyCosine hr hrj (hlater l rfl) hchildbefore
      change Real.exp loss ≤ Real.cos _ at hcos
      change _ ≤ G.sourcePrecision * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g + loss) := Real.exp_le_exp.mpr hlogcost
        _ = G.sourcePrecision * (Real.exp g * Real.exp loss) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log G.sourcePrecision_positive]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) G.sourcePrecision_positive.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hpositive := (Real.exp_pos (c / 2 * (A.test i).path.referenceLog r z.re)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left G.sourcePrecision_positive).mp hpositive).le
  exact hbaseline.trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg).trans hcost)

end Hilbert16.PackageProofs.WideRectangleUpgrade
