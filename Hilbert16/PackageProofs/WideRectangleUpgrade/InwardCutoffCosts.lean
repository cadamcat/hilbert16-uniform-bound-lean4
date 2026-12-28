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
Uniform inward cutoff costs and absorption of fixed exponential rate losses,
as used in the logarithm and rate corrections of §3, lines 379–411.
The estimates apply to the actual sources of any finite background request.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every inward cutoff with a common positive cost comparison retains
an exponential of twice its leading reference logarithm. -/
theorem exists_inward_cutoff_cost_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          Real.exp (2 * (A.test i).path.referenceLog child z.re) ≤ s.cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, hbase, _, hlog⟩ := exists_inward_cutoff_log_threshold G Q
  obtain ⟨base', K, hK, hbase', hcosine⟩ := exists_secondary_cosine_threshold base Q
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine a (2 * (A.commonBound + 1))
    (2 + (Q.bufferPower : ℝ))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound + 1 +
      (Q.bufferPower : ℝ) * Real.log K - Real.log c)
    (Q.bufferPower + 5) ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold base' T
  refine ⟨far, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z hband hside hready hnonzero
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog child z.re at hfT
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign j).logarithm r z).re
  let H := -1 - (Q.bufferPower : ℝ) * (f + Real.log K)
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hH : H ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp only [H]
    linarith
  have hleading := hlog i sign j r child z hband hside hready0 hr hrj hjchild
    hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hscalar := hT f hfT
  have hlogcost : 2 * f ≤ Real.log c + g + H := by
    dsimp only [H]
    linarith
  have hcost := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (2 * f) ≤ c *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (2 * f) ≤ c * Real.exp g
      calc
        _ ≤ Real.exp (Real.log c + g) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hc]
    | some l =>
      have hcos := hcosine i sign j r child l z hband hready' hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp (2 * f) ≤ c * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log c + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = c * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hc.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos (2 * f)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left hc).mp hproduct).le
  exact hbaseline.trans ((mul_le_mul_of_nonneg_right hcomparison hbasenonneg).trans hcost)


end Hilbert16.PackageProofs.WideRectangleUpgrade
