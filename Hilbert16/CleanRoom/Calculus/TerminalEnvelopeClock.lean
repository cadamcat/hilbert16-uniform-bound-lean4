import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalJoinClock
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SourceGeometry
/-! # Terminal source envelope at bounded clock values

The common double-exponential estimates for the cutoff and join sources
use numerical scale and gap thresholds. The joined threshold gives the
integrable spare-cost envelope with the same bound on anchor-clock values.
Source: `03-separation.tex:379–411,765–794,1335–1374`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- Every active cutoff source has a common lower bound for its cost,
including when it uses a secondary cosine. -/
theorem exists_cutoffSource_double_exponential_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ z, z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (Real.exp z.re) ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, baseClock, hbase, _, hlog⟩ := exists_supported_cutoff_log_threshold_clockWithin G Q clock
  obtain ⟨base', K, hK, baseClock', hbase', hcosine⟩ := exists_secondary_cosine_threshold_clockWithin base Q baseClock
  obtain ⟨T, hT1, hT⟩ := exists_cutoff_loss_absorption a (2 * (A.commonBound + 1))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound) K G.sourcePrecision
    (Q.bufferPower + 5) Q.bufferPower ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThresholdClockFree base' T
  refine ⟨far, baseClock'.enlargeClockFree _, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmechanism z hz hready hnonzero
  obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  have hband := (G.packet i sign).source_in_band q hnonzero
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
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
  have hlogcost : f ≤ Real.log G.sourcePrecision + g + H := by
    dsimp only [H]
    linarith
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp f ≤ G.sourcePrecision *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp f ≤ G.sourcePrecision * Real.exp g
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log G.sourcePrecision_positive]
    | some l =>
      have hcos := hcosine i sign ((G.packet i sign).sourceBand q) r child l z hband hready'
        hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp f ≤ G.sourcePrecision * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = G.sourcePrecision * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log G.sourcePrecision_positive]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) G.sourcePrecision_positive.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos f).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left G.sourcePrecision_positive).mp hproduct).le
  let P := (A.test i).path
  have last : child ≤ P.smallestNode := by
    have := P.smallest_last
    have := child.isLt
    change child.val ≤ P.smallestNode.val
    omega
  have hclock : Real.exp z.re ≤ P.referenceLog child z.re := by
    rw [← P.smallest_log z.re (path_start_lt_of_band_mem (A.test i).geometry hband)]
    exact referenceLog_antitone_of_clockFree_enlargement base' (zero_le_one.trans hT1) hready last
  exact (Real.exp_le_exp.mpr hclock).trans (hbaseline.trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg).trans hcost))

/-- The two source mechanisms share one integrable envelope with the same permitted clock bound. -/
theorem exists_coupledSourceEnvelope_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ envelope : CoupledSourceEnvelope G, ClockValuesAtMost envelope.far.threshold v := by
  obtain ⟨cutoff, cutoffClock, _, hcutoff⟩ := exists_cutoffSource_double_exponential_threshold_clockWithin G Q clock
  obtain ⟨join, joinClock, hjoin⟩ := exists_joinSource_double_exponential_threshold_clockWithin G Q clock
  let far := combineCoupledFarThreshold cutoff join
  have cost i sign q z (hz : z ∈ coupledDomain (A.test i).geometry sign p)
      (ready : far.threshold.Ready (A.test i).path z.re) (active : ((G.packet i sign).source q).value z ≠ 0) :
      Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ ((G.packet i sign).source q).cost z := by
    obtain ⟨left, right⟩ := combineCoupledFarThreshold_ready ready
    cases mechanism : ((G.packet i sign).source q).mechanism with
    | cutoff rule r band free before cosine later =>
      have lower := hcutoff i sign q rule r band free before cosine later mechanism z hz left active
      exact (Real.exp_le_exp.mpr (by linarith [Real.exp_pos z.re])).trans lower
    | join j band =>
      exact hjoin i sign q j band mechanism z right active
  have positive : (0 : ℝ) < 1 / 2 := by norm_num
  let envelope : CoupledSourceEnvelope G := {
    far := far
    costConstant := 1 / 2
    costConstant_positive := positive
    amplitude := ((G.sourcePrecision / 2) * (1 / 2))⁻¹
    amplitude_positive := inv_pos.mpr (mul_pos (div_pos G.sourcePrecision_positive zero_lt_two) positive)
    double_exponential := cost
    spare_cost := fun i sign q z hz ready active =>
      spare_cost_le_exp_neg_of_double_exponential (div_pos G.sourcePrecision_positive zero_lt_two) positive
        (cost i sign q z hz ready active) }
  refine ⟨envelope, ?_⟩
  simpa [envelope, far, combineCoupledFarThreshold] using clockValuesAtMost_append cutoffClock joinClock

#print axioms exists_coupledSourceEnvelope_clockWithin

end Hilbert16.CleanRoom
