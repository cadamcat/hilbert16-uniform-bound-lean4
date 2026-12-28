import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-!
Uniform inward cutoff costs and absorption of fixed exponential rate losses,
as used in the logarithm and rate corrections of §3, lines 379–411.
The estimates apply to the actual sources of any finite background request.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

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

/-- In a band no later than the retained rate, half the common source
precision absorbs any fixed exponential loss in that rate's logarithm. -/
theorem exists_inward_cutoff_absorption_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ p → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog p z.re ≤ (c / 2) * s.cost z ∧
            Real.exp (Real.exp z.re) ≤ s.cost z := by
  obtain ⟨base, hbase, hcost⟩ := exists_inward_cutoff_cost_threshold G Q hc
  obtain ⟨K, hK, hreference⟩ := exists_secondary_reference_log_bound A
  let level := max 1 (2 * D * K / c)
  have hlevel : 1 ≤ level := le_max_left _ _
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j s hcomparison hjp rule r hrj hr hbefore cosineNode hlater hmechanism
    z hband hside hready hnonzero
  obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
  have hcost' := hcost i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater
    hmechanism child hpositive hchildbefore z hband hside
    (raiseComparisonThreshold_ready_base hready) hnonzero
  let f := (A.test i).path.referenceLog child z.re
  let fp := (A.test i).path.referenceLog p z.re
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hf := raiseComparisonThreshold_level hready he
  rw [hexpr] at hf
  change level ≤ f at hf
  have hf1 : 1 ≤ f := hlevel.trans hf
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have horder := referenceLog_antitone_of_enlarged_ready base (zero_le_one.trans hlevel) hready
  have hlog := hreference i r child p z.re hstart hr (hrj.le.trans hjp) hchildbefore horder
  have hfp := (A.test i).geometry.reference_positive sign j p z.re hband.1
  have hupper : fp ≤ K * Real.exp f := by
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith : 0 < 1 + fp), Real.exp_add,
      Real.exp_log (zero_lt_one.trans hK)] at h
    change 1 + fp ≤ Real.exp f * K at h
    nlinarith
  have hscalar : D * K ≤ c / 2 * Real.exp f := by
    have hraw : 2 * D * K / c ≤ f := (le_max_right _ _).trans hf
    have hmul := (div_le_iff₀ hc).mp hraw
    have hexp : f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
    have hpay := mul_le_mul_of_nonneg_left hexp hc.le
    nlinarith
  have habsorb : D * fp ≤ c / 2 * s.cost z := by
    calc
      _ ≤ D * (K * Real.exp f) := mul_le_mul_of_nonneg_left hupper hD
      _ = (D * K) * Real.exp f := by ring
      _ ≤ (c / 2 * Real.exp f) * Real.exp f :=
        mul_le_mul_of_nonneg_right hscalar (Real.exp_pos f).le
      _ = c / 2 * Real.exp (2 * f) := by
        rw [mul_assoc, ← Real.exp_add, show f + f = 2 * f by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost' (by positivity)
  have hclock := exp_le_referenceLog_of_enlarged_ready base (zero_le_one.trans hlevel) hready
    (path_start_lt_of_band_mem (A.test i).geometry hband) child
  exact ⟨habsorb, (Real.exp_le_exp.mpr (by change Real.exp z.re ≤ 2 * f; linarith)).trans hcost'⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_inward_cutoff_cost_threshold
#print axioms Hilbert16.Separation.exists_inward_cutoff_absorption_threshold
