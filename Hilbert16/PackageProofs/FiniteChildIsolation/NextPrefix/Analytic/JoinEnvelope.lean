import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.CoupledGrowth.Top
/-!
Common numerical thresholds and double-exponential join-source costs.
These are the join estimates in §3, lines 769–777 and 1357–1374.
Only existing comparison expressions are retained when thresholds increase.
-/

open Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic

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

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
