import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.InwardCutoffCosts
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SecondaryCosine
/-!
Uniform decay of actual background defects after fixed exponential rate
losses. Both supported source mechanisms retain half their precision,
as required for the holomorphic logarithm and rate corrections in §3,
lines 379–411.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Any actual join source in an earlier original band absorbs a fixed
exponential rate loss, with a common double-exponential cost remaining. -/
theorem exists_join_source_absorption_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ p → ∀ t (ht : t < j), s.mechanism = .join t ht → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog p z.re ≤ (c / 2) * s.cost z ∧
            Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ s.cost z := by
  obtain ⟨base, hbase, hcost⟩ := exists_joinCost_reference_threshold G Q hc
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine (c / 2) 1 (2 * D) 0 0
    (by positivity) zero_lt_one
  let far := enlargeCoupledFarThreshold base (2 * T)
  have hlevel : 0 ≤ 2 * T := by linarith
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j s hcomparison hjp t ht hmechanism z hband hready hnonzero
  let f := (A.test i).path.referenceLog t z.re
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons t
  have hf := raiseComparisonThreshold_level hready he
  rw [hexpr] at hf
  change 2 * T ≤ f at hf
  have hscalar : D * f ≤ c / 2 * Real.exp (f / 2) := by
    have h := hT (f / 2) (by linarith)
    norm_num at h
    nlinarith
  have hcomp := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcomp
  change s.costLower * (A.test i).path.joinCost t z.re ≤ s.cost z at hcomp
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hnonneg : 0 ≤ (A.test i).path.joinCost t z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign t z.re (far.room_ready i z.re hstart hready sign t)).le
  have hU : Real.exp (f / 2) ≤ s.cost z :=
    (hcost i t z.re (raiseComparisonThreshold_ready_base hready) hstart).trans
      ((mul_le_mul_of_nonneg_right hcomparison hnonneg).trans hcomp)
  have horder := referenceLog_antitone_of_enlarged_ready base hlevel hready
  have hfp := horder (ht.le.trans hjp)
  have hclock := exp_le_referenceLog_of_enlarged_ready base hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) t
  constructor
  · exact (mul_le_mul_of_nonneg_left hfp hD).trans
      (hscalar.trans (mul_le_mul_of_nonneg_left hU (by positivity)))
  · exact (Real.exp_le_exp.mpr (by linarith)).trans hU

/-- One common permitted threshold absorbs the rate loss for either actual
source mechanism, retaining its original-band inward restriction. -/
theorem exists_inward_source_absorption_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ p → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog p z.re ≤ (c / 2) * s.cost z ∧
            Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ s.cost z := by
  obtain ⟨cutoff, hbase, hcutoff⟩ := exists_inward_cutoff_absorption_threshold G Q hc hD
  obtain ⟨join, _, hjoin⟩ := exists_join_source_absorption_threshold G Q hc hD
  let threshold : RateThreshold m := ⟨cutoff.threshold.comparisons ++ join.threshold.comparisons⟩
  have hleft {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      cutoff.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_left _ he)
  have hright {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      join.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_right _ he)
  let far : CoupledFarThreshold G := {
    threshold := threshold
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact cutoff.expressions e he
      · exact join.expressions e he
    packet_ready := fun i u h => cutoff.packet_ready i u (hleft h) }
  refine ⟨far, fun i u h => hbase i u (hleft h), ?_⟩
  intro i sign j s hcomparison hjp z hband hside hready hnonzero
  cases hmechanism : s.mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨habsorb, hcost⟩ := hcutoff i sign j s hcomparison hjp rule r hrj hr hbefore
      cosineNode hlater hmechanism z hband hside (hleft hready) hnonzero
    exact ⟨habsorb, (Real.exp_le_exp.mpr (by linarith [Real.exp_pos z.re])).trans hcost⟩
  | join t ht =>
    exact hjoin i sign j s hcomparison hjp t ht hmechanism z hband (hright hready) hnonzero

/-- The actual estimate of an individual source decays uniformly after
multiplication by a fixed exponential rate loss. -/
theorem exists_inward_source_decay_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        G.bounds.sourcePrecision ≤ s.costLower → G.bounds.sourcePrecision ≤ s.precision →
        s.prefactor ≤ G.bounds.constant → j ≤ p → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re →
          Real.exp (D * (A.test i).path.referenceLog p z.re) * ‖s.value z‖ ≤ K * Real.exp (-z.re) := by
  let c := G.bounds.sourcePrecision
  have hc : 0 < c := G.bounds.sourcePrecision_positive
  obtain ⟨far, hbase, habsorb⟩ := exists_inward_source_absorption_threshold G Q hc hD
  let amplitude := ((c / 2) * (1 / 2 : ℝ))⁻¹
  have ha : 0 < amplitude := inv_pos.mpr (mul_pos (by positivity) (by norm_num))
  let K := G.bounds.constant * amplitude
  refine ⟨far, K, mul_pos G.bounds.constant_positive ha, hbase, ?_⟩
  intro i sign j s hcomparison hprecision hprefactor hjp z hband hside hready
  by_cases hzero : s.value z = 0
  · rw [hzero, norm_zero, mul_zero]
    exact mul_nonneg (mul_pos G.bounds.constant_positive ha).le (Real.exp_pos _).le
  have hU := s.cost_positive z hband (far.packet_ready i z.re hready) hzero
  obtain ⟨hloss, hcost⟩ := habsorb i sign j s hcomparison hjp z hband hside hready hzero
  have hspare : Real.exp (-(c / 2) * s.cost z) ≤ amplitude * Real.exp (-z.re) :=
    spare_cost_le_exp_neg_of_double_exponential (by positivity) (by norm_num) hcost
  have hprecisionU := mul_le_mul_of_nonneg_right hprecision hU.le
  calc
    _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) *
        (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
      mul_le_mul_of_nonneg_left (s.estimate z hband (far.packet_ready i z.re hready)) (Real.exp_pos _).le
    _ = s.prefactor * Real.exp (D * (A.test i).path.referenceLog p z.re + -s.precision * s.cost z) := by
      rw [Real.exp_add]
      ring
    _ ≤ s.prefactor * Real.exp (-(c / 2) * s.cost z) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by change c * s.cost z ≤ _ at hprecisionU; linarith))
        s.prefactor_positive.le
    _ ≤ G.bounds.constant * (amplitude * Real.exp (-z.re)) :=
      mul_le_mul hprefactor hspare (Real.exp_pos _).le G.bounds.constant_positive.le
    _ = K * Real.exp (-z.re) := by dsimp only [K]; ring

/-- Each actual current background has a uniform decaying defect after the
same rate loss in the forward window, using the supplied finite source count and precision.
Source: 03-separation.tex:91–147,174–205. -/
theorem exists_band_background_decay_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → j ≤ p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        Real.exp (D * (A.test i).path.referenceLog p z.re) *
          ‖pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z‖ ≤
          K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, hbase, hsource⟩ := exists_inward_source_decay_threshold G Q hD
  refine ⟨far, (G.bounds.sourceCount + 1 : ℝ) * K, mul_pos (by positivity) hK, hbase, ?_⟩
  intro i sign j r z hband hside hjp hanchor hready
  let S := backgroundPathSources G Q i sign j r
  have hcount : S.count ≤ G.bounds.sourceCount :=
    G.bounds.source_count i sign j (.background sign j r) _ [] Q.zeroth .path
  have hterm (q : Fin S.count) :
      Real.exp (D * (A.test i).path.referenceLog p z.re) * ‖(S.source q).value z‖ ≤
        K * Real.exp (-z.re) :=
    hsource i sign j (S.source q)
      (G.bounds.source_cost_lower i sign j (.background sign j r) _ [] Q.zeroth .path q)
      (G.bounds.source_precision i sign j (.background sign j r) _ [] Q.zeroth .path q)
      (G.bounds.source_prefactor i sign j (.background sign j r) _ [] Q.zeroth .path q)
      hjp z hband hside hready
  rw [band_background_defect_eq_sources G Q ⟨hband, hside⟩
    ⟨hanchor, far.packet_ready i z.re hready⟩]
  change Real.exp _ * ‖∑ q, (S.source q).value z‖ ≤ _
  calc
    _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) * ∑ q, ‖(S.source q).value z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ q, Real.exp (D * (A.test i).path.referenceLog p z.re) * ‖(S.source q).value z‖ :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _q : Fin S.count, K * Real.exp (-z.re) := Finset.sum_le_sum fun q _ => hterm q
    _ = (S.count : ℝ) * (K * Real.exp (-z.re)) := by simp
    _ ≤ (G.bounds.sourceCount + 1 : ℝ) * (K * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hcount)
        (mul_nonneg hK.le (Real.exp_pos _).le)
    _ = _ := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_join_source_absorption_threshold
#print axioms Hilbert16.Separation.exists_inward_source_absorption_threshold
#print axioms Hilbert16.Separation.exists_inward_source_decay_threshold
#print axioms Hilbert16.Separation.exists_band_background_decay_threshold
