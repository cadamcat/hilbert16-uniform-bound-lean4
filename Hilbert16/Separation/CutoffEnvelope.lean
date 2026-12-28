import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-!
Uniform scalar absorption and double-exponential lower bounds for actual
supported cutoff costs, as used in §3, lines 379–411 and 765–794.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

/-- A fixed finite array has a common positive lower bound for its positive
entries, including when it has no positive entries. -/
theorem exists_positive_coefficient_lower {m : ℕ} (a : Fin m → Fin m → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r child, 0 < a r child → c ≤ a r child := by
  classical
  let f : Fin m × Fin m → ℝ := fun t => if 0 < a t.1 t.2 then a t.1 t.2 else 1
  have hf (t : Fin m × Fin m) : 0 < f t := by
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact zero_lt_one
  have hfinite (s : Finset (Fin m × Fin m)) :
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ s, c ≤ f t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨c, hc, hb⟩ := ih
      refine ⟨min (f t) c, lt_min (hf t) hc, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hb v hv)
  obtain ⟨c, hc, hb⟩ := hfinite Finset.univ
  refine ⟨c, hc, ?_⟩
  intro r child hpositive
  simpa only [f, hpositive, ite_true] using hb (r, child) (Finset.mem_univ _)

/-- An exponential divided by a fixed polynomial eventually dominates
every fixed affine function, with a numerical threshold. -/
theorem exists_exp_div_pow_ge_affine (a d L B : ℝ) (P : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      L * f + B ≤ a * Real.exp f / (d * (1 + f) ^ P) := by
  let M := |L| + |B| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let D := d * (2 : ℝ) ^ P * M
  have hD : 0 < D := mul_pos (mul_pos hd (pow_pos (by norm_num) _)) hM
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (P + 1) zero_lt_one).const_mul_left D).bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f hf
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  have hpow : (1 + f) ^ P ≤ (2 : ℝ) ^ P * f ^ P := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hlinear : L * f + B ≤ M * f := by
    have hL := mul_le_mul_of_nonneg_right (le_abs_self L) hf0
    have hB := mul_le_mul_of_nonneg_left hf1 (abs_nonneg B)
    dsimp only [M]
    nlinarith [le_abs_self B]
  apply hlinear.trans
  apply (le_div_iff₀ (mul_pos hd (pow_pos (by linarith) _))).mpr
  calc
    M * f * (d * (1 + f) ^ P) ≤ M * f * (d * ((2 : ℝ) ^ P * f ^ P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hd.le) (mul_nonneg hM.le hf0)
    _ = D * f ^ (P + 1) := by dsimp only [D]; rw [pow_succ]; ring
    _ ≤ a * Real.exp f := hb

/-- The common leading buffer absorbs the background, secondary cosine and
positive source prefactor while retaining the leading logarithm itself. -/
theorem exists_cutoff_loss_absorption (a d B K c : ℝ) (P N : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      f ≤ a * Real.exp f / (d * (1 + f) ^ P) - B - 1 -
        (N : ℝ) * (f + Real.log K) + Real.log c := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine a d (1 + (N : ℝ))
    (B + 1 + (N : ℝ) * Real.log K - Real.log c) P ha hd
  refine ⟨T, hT1, ?_⟩
  intro f hf
  linarith [hT f hf]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every active actual cutoff source has a common double-exponential cost
bound after a permitted numerical narrowing, including its optional cosine. -/
theorem exists_cutoffSource_double_exponential_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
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
          Real.exp (Real.exp z.re) ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, hbase, _, hlog⟩ := exists_supported_cutoff_log_threshold G Q
  obtain ⟨base', K, hK, hbase', hcosine⟩ := exists_secondary_cosine_threshold base Q
  obtain ⟨T, hT1, hT⟩ := exists_cutoff_loss_absorption a (2 * (A.commonBound + 1))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound) K G.sourcePrecision
    (Q.bufferPower + 5) Q.bufferPower ha (by linarith [A.commonBound_positive])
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
  have hclock := exp_le_referenceLog_of_enlarged_ready base' (zero_le_one.trans hT1) hready
    (path_start_lt_of_band_mem (A.test i).geometry hband) child
  exact (Real.exp_le_exp.mpr hclock).trans (hbaseline.trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg).trans hcost))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_positive_coefficient_lower
#print axioms Hilbert16.Separation.exists_exp_div_pow_ge_affine
#print axioms Hilbert16.Separation.exists_cutoff_loss_absorption
#print axioms Hilbert16.Separation.exists_cutoffSource_double_exponential_threshold
