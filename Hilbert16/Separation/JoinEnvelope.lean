import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
Common numerical thresholds and double-exponential join-source costs.
These are the join estimates in §3, lines 769–777 and 1357–1374.
Only existing comparison expressions are retained when thresholds increase.
-/

open Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Retain the old threshold and increase every named reference comparison. -/
noncomputable def raiseComparisonThreshold {m : ℕ}
    (base reference : RateThreshold m) (level : ℝ) : RateThreshold m :=
  ⟨base.comparisons ++ reference.comparisons.map (fun e => (e.1, max e.2 level))⟩

theorem raiseComparisonThreshold_ready_base {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u) : base.Ready P u := by
  intro e he
  exact h e (List.mem_append_left _ he)

theorem raiseComparisonThreshold_level {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u)
    {e : RateExpression m × ℝ} (he : e ∈ reference.comparisons) :
    level ≤ e.1.eval P u := by
  have hmem : (e.1, max e.2 level) ∈ (raiseComparisonThreshold base reference level).comparisons :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact (le_max_right _ _).trans (h _ hmem)

/-- Membership in an original angular band lies on the working path ray. -/
theorem path_start_lt_of_band_mem {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) : P.start < z.re := by
  apply geometry.path_start.trans_lt
  simpa only [geometry.common_start] using hz.1

/-- The coupled domain also lies on the working path ray. -/
theorem path_start_lt_of_coupledDomain_mem {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hz : z ∈ coupledDomain geometry sign p) : P.start < z.re := by
  obtain ⟨j, _, hband, _⟩ := hz
  exact path_start_lt_of_band_mem geometry hband

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Increasing the original named comparisons preserves packet and room
readiness and introduces no new comparison expression. -/
noncomputable def enlargeCoupledFarThreshold (base : CoupledFarThreshold G) (level : ℝ) :
    CoupledFarThreshold G where
  threshold := raiseComparisonThreshold base.threshold A.threshold level
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact base.expressions e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  packet_ready := fun i u h => base.packet_ready i u (raiseComparisonThreshold_ready_base h)

/-- Every permitted finite threshold is eventually ready on each member. -/
theorem eventually_ready_coupledFarThreshold (far : CoupledFarThreshold G) (i : ι) :
    ∀ᶠ u in atTop, far.threshold.Ready (A.test i).path u := by
  change ∀ᶠ u in atTop, ∀ e ∈ far.threshold.comparisons, e.2 ≤ e.1.eval (A.test i).path u
  apply (eventually_all_finite (List.finite_toSet far.threshold.comparisons)).mpr
  intro e he
  obtain ⟨t, ht, hexpr⟩ := far.expressions e he
  have hb := (A.comparisons_diverge i t ht).eventually (eventually_ge_atTop e.2)
  rw [← hexpr] at hb
  exact hb

/-- Every reference logarithm dominates the actual smallest logarithm on
a common threshold with nonnegative gap comparisons. -/
theorem exp_le_referenceLog_of_enlarged_ready (base : CoupledFarThreshold G)
    {level : ℝ} (hlevel : 0 ≤ level) {i : ι} {u : ℝ}
    (hready : (enlargeCoupledFarThreshold base level).threshold.Ready (A.test i).path u)
    (hstart : (A.test i).path.start < u)
    (j : Fin m) : Real.exp u ≤ (A.test i).path.referenceLog j u := by
  let P := (A.test i).path
  have hsmall := P.smallest_log u hstart
  have hjlast : j ≤ P.smallestNode := by
    have hj := j.isLt
    have hs := P.smallest_last
    change j.val ≤ P.smallestNode.val
    omega
  rcases lt_or_eq_of_le hjlast with hj | hj
  · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j P.smallestNode hj
    have hgap := raiseComparisonThreshold_level hready he
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    linarith
  · change Real.exp u ≤ P.referenceLog j u
    rw [hj, hsmall]

/-- A fixed polylogarithmic rate bound is absorbed by half an exponential,
uniformly over the rate variable and any fixed positive cost prefactor. -/
theorem exists_exp_half_le_scaled_exp_div_of_polylog (D a : ℝ) (N : ℕ)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f L : ℝ, T ≤ f → 0 < L →
      L ≤ D * f * (1 + Real.log f) ^ N → Real.exp (f / 2) ≤ a * (Real.exp f / L) := by
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left D).bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f L hf hL hrate
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hlog0 := Real.log_nonneg hf1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf1)
  have hpow : (1 + Real.log f) ^ N ≤ f ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  rw [show (1 / 2 : ℝ) * f = f / 2 by ring] at hb
  have hupper : L ≤ a * Real.exp (f / 2) := by
    calc
      L ≤ D * f * (1 + Real.log f) ^ N := hrate
      _ ≤ D * f * f ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hf0)
      _ = D * f ^ (N + 1) := by rw [pow_succ]; ring
      _ ≤ a * Real.exp (f / 2) := hb
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hL).mpr
  calc
    Real.exp (f / 2) * L ≤ Real.exp (f / 2) * (a * Real.exp (f / 2)) :=
      mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le
    _ = a * (Real.exp (f / 2) * Real.exp (f / 2)) := by ring
    _ = a * Real.exp f := by rw [← Real.exp_add]; congr 2; ring

/-- A double-exponential cost gives a common spare-cost exponential envelope
on the entire real line, with an explicit positive amplitude. -/
theorem spare_cost_le_exp_neg_of_double_exponential {a c U u : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hU : Real.exp (c * Real.exp u) ≤ U) :
    Real.exp (-a * U) ≤ (a * c)⁻¹ * Real.exp (-u) := by
  have hUc : c * Real.exp u ≤ U := by linarith [Real.add_one_le_exp (c * Real.exp u)]
  have hExp : a * c * Real.exp u ≤ Real.exp (a * U) := by
    calc
      _ = a * (c * Real.exp u) := by ring
      _ ≤ a * U := mul_le_mul_of_nonneg_left hUc ha.le
      _ ≤ Real.exp (a * U) := by linarith [Real.add_one_le_exp (a * U)]
  have h := inv_anti₀ (mul_pos (mul_pos ha hc) (Real.exp_pos u)) hExp
  have hleft : Real.exp (-a * U) = (Real.exp (a * U))⁻¹ := by
    rw [show -a * U = -(a * U) by ring, Real.exp_neg]
  rw [hleft, Real.exp_neg]
  simpa only [mul_inv_rev, mul_comm] using h

/-- The common double-exponential lower bound supplies the full supported
source envelope, including its spare-cost estimate with explicit amplitude. -/
theorem coupledSourceEnvelope_of_double_exponential (G : CoupledFamily A E p ell)
    (far : CoupledFarThreshold G) (c : ℝ) (hc : 0 < c)
    (hcost : ∀ i sign q z, z ∈ coupledDomain (A.test i).geometry sign p →
      far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
      Real.exp (c * Real.exp z.re) ≤ ((G.packet i sign).source q).cost z) :
    Nonempty (CoupledSourceEnvelope G) := by
  refine ⟨{
    far := far
    costConstant := c
    costConstant_positive := hc
    amplitude := ((G.sourcePrecision / 2) * c)⁻¹
    amplitude_positive := inv_pos.mpr (mul_pos (div_pos G.sourcePrecision_positive zero_lt_two) hc)
    double_exponential := hcost
    spare_cost := ?_ }⟩
  intro i sign q z hz hready hnonzero
  exact spare_cost_le_exp_neg_of_double_exponential
    (div_pos G.sourcePrecision_positive zero_lt_two) hc (hcost i sign q z hz hready hnonzero)

/-- A common positive cost factor retains the half-exponential of every
actual join reference logarithm on one permitted threshold. -/
theorem exists_joinCost_reference_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((A.test i).path.referenceLog j u / 2) ≤ c * (A.test i).path.joinCost j u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound c Q.polylogPower A.commonBound_positive hc
  let far := enlargeCoupledFarThreshold Q.far T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j u hready hstart
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog j u at hfT
  have hroom := far.room_ready i u hstart hready true j
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le (hT1.trans hfT)
  have hlog := Real.log_nonneg (hT1.trans hfT)
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith)
    (Q.polylog_bound i)
  have hrate' : (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ Q.polylogPower := by
    calc
      _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)
  exact hT _ _ hfT ((A.test i).geometry.rates_positive true j u hroom) hrate'

/-- The actual join costs, including the common positive source-cost
prefactor, have one double-exponential lower bound on a common threshold. -/
theorem exists_joinCost_double_exponential_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((1 / 2 : ℝ) * Real.exp u) ≤ G.sourcePrecision * (A.test i).path.joinCost j u := by
  obtain ⟨base, hbase, hcost⟩ := exists_joinCost_reference_threshold G Q G.sourcePrecision_positive
  let far := enlargeCoupledFarThreshold base 0
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i j u hready hstart
  have hclock := exp_le_referenceLog_of_enlarged_ready base le_rfl hready ((A.test i).geometry.path_start.trans_lt hstart) j
  calc
    _ ≤ Real.exp ((A.test i).path.referenceLog j u / 2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ G.sourcePrecision * (A.test i).path.joinCost j u :=
      hcost i j u (raiseComparisonThreshold_ready_base hready) hstart

/-- Every active actual join source inherits the same double-exponential
cost lower bound, using its supported original band and cost comparison. -/
theorem exists_joinSource_double_exponential_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (j : Fin m)
        (hj : j < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join j hj →
        ∀ z, far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨far, _, hcost⟩ := exists_joinCost_double_exponential_threshold G Q
  refine ⟨far, ?_⟩
  intro i sign q j hj hmechanism z hready hnonzero
  have hband := (G.packet i sign).source_in_band q hnonzero
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hcomp := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcomp
  change ((G.packet i sign).source q).costLower * (A.test i).path.joinCost j z.re ≤
    ((G.packet i sign).source q).cost z at hcomp
  have hpositive : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re (far.room_ready i z.re hstart hready sign j)).le
  exact (hcost i j z.re hready hstart).trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hpositive).trans hcomp)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.enlargeCoupledFarThreshold
#print axioms Hilbert16.Separation.eventually_ready_coupledFarThreshold
#print axioms Hilbert16.Separation.exp_le_referenceLog_of_enlarged_ready
#print axioms Hilbert16.Separation.exists_exp_half_le_scaled_exp_div_of_polylog
#print axioms Hilbert16.Separation.spare_cost_le_exp_neg_of_double_exponential
#print axioms Hilbert16.Separation.coupledSourceEnvelope_of_double_exponential
#print axioms Hilbert16.Separation.exists_joinCost_reference_threshold
#print axioms Hilbert16.Separation.exists_joinCost_double_exponential_threshold
#print axioms Hilbert16.Separation.exists_joinSource_double_exponential_threshold
