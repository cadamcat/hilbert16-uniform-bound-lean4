import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEngine
import Hilbert16.PackageProofs.SourceRatios.CutoffGtRegimes
import Hilbert16.PackageProofs.SourceRatios.DomainStart
import Hilbert16.PackageProofs.SourceRatios.PointCutoffLog
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.SourceEscape
/-!
# Uniform escape of all supported source costs

Source: 03-separation.tex:549–550,640–700,776–795.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Cutoff sources whose leading child lies beyond the outer index escape the
proxy barrier: in the small regime the cost exceeds the barrier by the
exponential of a diverging gap over a polylogarithmic factor, and in the large
regime the buffer cost of the leading child dominates the outer scale.
Source: 03-separation.tex:640–700, 776–786. -/
theorem exists_cutoffSource_escape_barrier_leading_gt (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) {L : ℝ} (hL : 0 < L) :
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        p < child →
        ∀ z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
          (0 < p.val → (A.test i).geometry.commonStart + 1 ≤ z.re) →
          H.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          L * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  by_cases hp0 : p.val = 0
  · refine ⟨Q.far, fun _ _ h => h, ?_⟩
    intro i sign q rule r hrj _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exfalso
    have h1 := (G.packet i sign).sourceBand_le q
    have h2 : r.val < ((G.packet i sign).sourceBand q).val := hrj
    have h3 : ((G.packet i sign).sourceBand q).val ≤ p.val := h1
    omega
  have htaylor : 1 ≤ R.taylorOrder := le_trans (by norm_num) (Q.taylor_order (Nat.pos_of_ne_zero hp0))
  obtain ⟨δ, T, Lmin, Smin, Kc, cS, acoef, K, hδ, hT1, hL1, hS1, hKc, hcS, hacoef, hK, hengine⟩ :=
    exists_cutoff_gt_engine Q B htaylor
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  have hcompB := B.comparison_positive
  obtain ⟨E0, hE0eq⟩ : ∃ x : ℝ, x = 2 + |B.sideWeight| * (m : ℝ) := ⟨_, rfl⟩
  have hE0 : 0 < E0 := by rw [hE0eq]; positivity
  obtain ⟨Cp, hCpeq⟩ : ∃ x : ℝ, x = (R.taylorOrder + 2 : ℝ) * A.commonBound := ⟨_, rfl⟩
  -- the crude cost for a small barrier
  obtain ⟨δ', T', hδ', hT'1, hcoeff', htail'⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef', hacoef', hacoeff'⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K', hK', hsec'⟩ := exists_secondary_reference_log_bound A
  obtain ⟨Te, hTe1, hTe⟩ := exists_exp_div_pow_ge_affine acoef' (2 * (A.commonBound + 1))
    (Q.bufferPower : ℝ) (Cp + 1 + (Q.bufferPower : ℝ) * Real.log K' - Real.log G.sourcePrecision +
      |Real.log (2 * L * E0)|) (Q.bufferPower + 5) hacoef' (by positivity)
  -- the gap condition for every earlier index
  obtain ⟨TJ, hTJ1, hTJ⟩ := exists_rate_polylog_le_exp (L * Kc * (1 + A.commonBound) /
    G.sourcePrecision) Q.polylogPower (by positivity)
  -- the large regime
  obtain ⟨TL, hTL1, hTL⟩ := exists_large_regime_scalar acoef (2 * (A.commonBound + 1)) cS 1
    (Q.bufferPower : ℝ) (Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
      |Real.log (L * B.comparison)|) (Q.bufferPower + 5) 0 Q.polylogPower hacoef (by positivity) hcS
    zero_le_one
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < min (min δ δ') (1 / 2) by positivity)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ := Hilbert16.PackageProofs.HolomorphicProxies.exists_coupled_threshold_real_floor Q.far (max (max Ue Ub) 0 + 1)
  obtain ⟨level0, hlevel0eq⟩ : ∃ x : ℝ, x = max (max (max Lmin Smin) (max T T'))
      (max Te (max TJ TL)) := ⟨_, rfl⟩
  obtain ⟨level, hlevelfull⟩ : ∃ x : ℝ, x = max level0 A.commonBound := ⟨_, rfl⟩
  have hlC : A.commonBound ≤ level := by rw [hlevelfull]; exact le_max_right _ _
  have hl0 : level0 ≤ level := by rw [hlevelfull]; exact le_max_left _ _
  have hlL : Lmin ≤ level := by
    refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlS : Smin ≤ level := by
    refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlT : T ≤ level := by
    refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hlT' : T' ≤ level := by
    refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hlTe : Te ≤ level := by refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hlTJ : TJ ≤ level := by
    refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlTL : TL ≤ level := by
    refine le_trans ?_ hl0; rw [hlevel0eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨H, fun i u h => hfloorBase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmech σ hσpos hσbefore hpσ z hz hmargin hready hnz
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hzc := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hpath : (A.test i).path.start ≤ z.re :=
    ((A.test i).geometry.path_start.trans_lt hzc).le
  have hzU' : max (max Ue Ub) 0 + 1 < z.re := hfloor i z.re hpath hrFloor
  have hzU : max Ue Ub + 1 < z.re := by linarith [le_max_left (max Ue Ub) 0]
  have hz0 : 0 < z.re := by linarith [le_max_right (max Ue Ub) 0]
  have hstartMargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re := by
    have h1 := hmargin (Nat.pos_of_ne_zero hp0)
    have h2 : Real.exp (-z.re) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hlog : ∀ l, level ≤ (A.test i).path.referenceLog l z.re := by
    intro l
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hspeed : ∀ l, level ≤ (A.test i).path.rate l z.re := by
    intro l
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgap : ∀ c l : Fin m, c < l →
      level ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re := by
    intro c l hcl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons c l hcl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have herrNear' : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ min (min δ δ') (1 / 2) := by
    intro v hv hcv
    exact (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt hcv).le).trans (hUe v (by linarith [hv.1, le_max_left Ue Ub])).le
  have herrNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ min δ (1 / 2) := fun v hv hcv =>
    (herrNear' v hv hcv).trans (min_le_min_right _ (min_le_left _ _))
  have herrB : B.error.value z.re ≤ 1 := (hUb z.re (by linarith [le_max_right Ue Ub])).le
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure ⟨sign, hz⟩)
  have horderz : Antitone (fun t => (A.test i).path.referenceLog t z.re) :=
    antitone_referenceLog_of_adjacent (A.test i).path z.re (fun t ht => by
      have := hgap t ⟨t.val + 1, ht⟩ (by change t.val < t.val + 1; omega)
      have : (0 : ℝ) ≤ level := by linarith [hlog p, hL1]
      linarith)
  by_cases hxsmall : B.x i z < 2 * E0
  · -- a small barrier: the crude cost
    have hband := (G.packet i sign).source_in_band q hnz
    have him : |z.im| ≤ 1 := by
      have hw := (A.test i).geometry.angular_width sign ((G.packet i sign).sourceBand q) z hband
      have hΛ := hspeed ((G.packet i sign).sourceBand q)
      have hΛpos : 0 < (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re := by linarith
      calc |z.im| ≤ (A.test i).geometry.constant /
            (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re := hw
        _ ≤ 1 := by
            rw [div_le_one hΛpos]
            have := A.geometry_bound i
            linarith [hlC]
    have herrz : (A.test i).geometry.error.value z.re ≤ min δ' (1 / 2) :=
      (herrNear' z.re ⟨by linarith, by linarith⟩
        (by linarith [hstartMargin, Real.exp_pos (-z.re)])).trans (min_le_min_right _ (min_le_right _ _))
    have hcost := point_cutoff_cost_ge Q hδ' hcoeff' htail' hacoef' hacoeff' hK' hsec' hmech hσpos
      hσbefore hzo ((B.far).packet_ready i z.re (B.ready i z ⟨sign, hz⟩)) hnz him herrz
      (fun l hl => hlT'.trans (hgap σ l hl)) horderz
    have hfσ := hlTe.trans (hlog σ)
    have h := hTe ((A.test i).path.referenceLog σ z.re) hfσ
    have hsc : (A.test i).path.scale σ z.re = Real.exp ((A.test i).path.referenceLog σ z.re) := rfl
    have habs := le_abs_self (Real.log (2 * L * E0))
    have hexpo : Real.log (2 * L * E0) ≤ Real.log G.sourcePrecision +
        (acoef' * (A.test i).path.scale σ z.re /
            (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog σ z.re) ^
              (Q.bufferPower + 5)) - (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
        (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog σ z.re + Real.log K') := by
      rw [hsc]; rw [hCpeq] at h; linarith
    have hpos2 : 0 < 2 * L * E0 := by positivity
    calc L * B.x i z ≤ L * (2 * E0) := mul_le_mul_of_nonneg_left hxsmall.le hL.le
      _ = Real.exp (Real.log (2 * L * E0)) := by rw [Real.exp_log hpos2]; ring
      _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost
  · -- a large barrier: the engine with the factor `L`
    push_neg at hxsmall
    refine hengine i sign q rule r hrj hr hbefore cosineNode hlater hmech σ hσpos hσbefore hpσ
      z hz hnz hstartMargin herrNear herrB (fun l => hlL.trans (hlog l)) (fun l => hlS.trans (hspeed l))
      (fun c l hcl => hlT.trans (hgap c l hcl)) L hL.le (by rw [← hE0eq]; exact hxsmall) ?_ ?_
    · -- every earlier index pays the gap condition
      intro t ht
      have hroom : ((A.test i).geometry.room true t).start < z.re := by
        rw [(A.test i).geometry.common_start]; exact hzc
      set J := (A.test i).path.referenceLog t z.re - (A.test i).path.referenceLog p z.re with hJ
      have hJ1 : TJ ≤ J := hlTJ.trans (hgap t p ht)
      have hJ1' : 1 ≤ J := hTJ1.trans hJ1
      have hgapb := ((A.test i).geometry.real_gap_bounds true t t p z.re hroom ht).2
      have hlogJ := Real.log_nonneg hJ1'
      have hJ' : (A.test i).path.rate t z.re - (A.test i).path.rate p z.re ≤
          A.commonBound * J * (1 + Real.log J) ^ Q.polylogPower :=
        hgapb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) (by linarith))
          (pow_le_pow_right₀ (by linarith) (Q.polylog_bound i)) (by positivity) (by positivity))
      have hone : 1 ≤ J * (1 + Real.log J) ^ Q.polylogPower :=
        one_le_mul_of_one_le_of_one_le hJ1' (one_le_pow₀ (by linarith))
      have h1 : 1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
          (1 + A.commonBound) * (J * (1 + Real.log J) ^ Q.polylogPower) := by nlinarith
      have h2 := hTJ J hJ1
      have h3 : L * Kc * ((1 + A.commonBound) * (J * (1 + Real.log J) ^ Q.polylogPower)) ≤
          G.sourcePrecision * Real.exp J := by
        have heq : L * Kc * ((1 + A.commonBound) * (J * (1 + Real.log J) ^ Q.polylogPower)) =
            G.sourcePrecision * (L * Kc * (1 + A.commonBound) / G.sourcePrecision * J *
              (1 + Real.log J) ^ Q.polylogPower) := by field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left h2 hσ.le
      calc L * Kc * (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
          L * Kc * ((1 + A.commonBound) * (J * (1 + Real.log J) ^ Q.polylogPower)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := h3
    · -- the large regime: the leading child's buffer dominates the outer scale
      intro hregime
      left
      have ht := hlTL.trans (hlog p)
      have hfσ0 : 0 ≤ (A.test i).path.referenceLog σ z.re := by linarith [hlog σ, hL1, hlL]
      have h := hTL ((A.test i).path.referenceLog p z.re) ((A.test i).path.referenceLog σ z.re) ht
        hfσ0 hregime.le
      simp only [pow_zero, mul_one] at h
      have hsc : (A.test i).path.scale σ z.re = Real.exp ((A.test i).path.referenceLog σ z.re) := rfl
      have habs := le_abs_self (Real.log (L * B.comparison))
      have hexpo : Real.log (L * B.comparison) + (A.test i).path.referenceLog p z.re ≤
          Real.log G.sourcePrecision +
          (acoef * (A.test i).path.scale σ z.re /
              (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog σ z.re) ^
                (Q.bufferPower + 5)) - (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
          (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog σ z.re + Real.log K) := by
        rw [hsc]; rw [hCpeq] at h; linarith
      have hpos2 : 0 < L * B.comparison := by positivity
      calc L * B.x i z ≤ L * (B.comparison * (A.test i).path.scale p z.re) :=
            mul_le_mul_of_nonneg_left hxz hL.le
        _ = Real.exp (Real.log (L * B.comparison) + (A.test i).path.referenceLog p z.re) := by
            rw [Real.exp_add, Real.exp_log hpos2]; simp only [FreePath.scale]; ring
        _ ≤ _ := Real.exp_le_exp.mpr hexpo

/-- Every supported source escapes the proxy barrier uniformly.
Source: 03-separation.tex:549–550, 776–795. -/
theorem exists_supportedSource_escape_barrier (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) {L : ℝ} (hL : 0 < L) :
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        (0 < p.val → (A.test i).geometry.commonStart + 1 ≤ z.re) →
        H.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        L * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨Hj, hHj, hjoin⟩ := exists_joinSource_escape_barrier G Q B hL
  obtain ⟨Hle, _, hle⟩ := exists_cutoffSource_escape_barrier_leading_le G Q B hL
  obtain ⟨Hgt, _, hgt⟩ := exists_cutoffSource_escape_barrier_leading_gt G Q B hL
  refine ⟨combineCoupledFarThreshold Hj (combineCoupledFarThreshold Hle Hgt),
    fun i u h => hHj i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign q z hz hmargin hready hnonzero
  have h₁ := combineCoupledFarThreshold_ready hready
  have h₂ := combineCoupledFarThreshold_ready h₁.2
  cases hmech : ((G.packet i sign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · exact hle i sign q rule r hrj hr hbefore cosineNode hlater hmech child hpositive
        hchildbefore hchild z hz h₂.1 hnonzero
    · exact hgt i sign q rule r hrj hr hbefore cosineNode hlater hmech child hpositive
        hchildbefore hchild z hz hmargin h₂.2 hnonzero
  | join t ht =>
    exact hjoin i sign q t ht hmech z hz h₁.1 hnonzero

end Hilbert16.PackageProofs.SourceRatios
