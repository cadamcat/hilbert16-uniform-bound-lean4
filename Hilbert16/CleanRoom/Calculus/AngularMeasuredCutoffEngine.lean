import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredCutoffBaseline
import Hilbert16.CleanRoom.Calculus.NumberCutoffGtEngine
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffGtRegimes
import Hilbert16.Separation.CutoffGtSmall
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterLeadingCutoffs
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.PointTaylor
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceWindows
/-! # The scaled cutoff comparison

The pointwise calculation scales the actual cost and keeps the separate numerical floor for the small case.
Source: 03-separation.tex:640–700.
-/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}


set_option maxHeartbeats 6000000 in
theorem exists_cutoff_gt_engine_of_lower_scaled_of_spare (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (htaylor : 1 ≤ R.taylorOrder) (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∃ (δ T Lmin Smin cS acoef K : ℝ), 0 < δ ∧ 1 ≤ T ∧ 1 ≤ Lmin ∧ 1 ≤ Smin ∧
      0 < cS ∧ 0 < acoef ∧ 1 < K ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ σ : Fin m, 0 < F.coefficient r σ → (∀ l, l < σ → F.coefficient r l = 0) → p < σ →
        ∀ z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ((G.packet i sign).source q).value z ≠ 0 →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        (∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
          (A.test i).geometry.error.value v ≤ min δ (1 / 2)) →
        B.error.value z.re ≤ 1 →
        (∀ l, Lmin ≤ (A.test i).path.referenceLog l z.re) →
        (∀ l, Smin ≤ (A.test i).path.rate l z.re) →
        (∀ c l : Fin m, c < l →
          T ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) →
        ∀ Φ multiplier floor : ℝ, 0 ≤ multiplier → 0 ≤ floor →
        (¬ (cS * (A.test i).path.referenceLog p z.re ^ 2 <
            Real.exp ((A.test i).path.referenceLog σ z.re) *
              (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2)) →
          floor ≤ multiplier * ((G.packet i sign).source q).costLower) →
        0 ≤ Φ → 2 * (2 + |B.sideWeight| * (m : ℝ)) ≤ B.x i z →
        (¬ (cS * (A.test i).path.referenceLog p z.re ^ 2 <
            Real.exp ((A.test i).path.referenceLog σ z.re) *
              (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2)) →
          (Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) ≤
            floor * Real.exp ((A.test i).path.referenceLog r z.re - 1)) ∧
          ∀ l, cosineNode = some l → l < p →
            Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) *
              (1 + 3 * Real.pi / (2 * min ((e / 2) / 8) (1 / 2)) *
                ((A.test i).path.rate l z.re - (A.test i).path.rate p z.re)) ≤
              floor * Real.exp ((A.test i).path.referenceLog r z.re - 1)) →
        (cS * (A.test i).path.referenceLog p z.re ^ 2 <
            Real.exp ((A.test i).path.referenceLog σ z.re) *
              (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2) →
          Φ * B.x i z ≤ multiplier * Real.exp (Real.log G.sourcePrecision +
            (acoef * (A.test i).path.scale σ z.re /
                (2 * (A.commonBound + 1) *
                  (1 + (A.test i).path.referenceLog σ z.re) ^ (Q.bufferPower + 5)) -
              (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
            (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog σ z.re + Real.log K)) ∨
          Φ * B.x i z ≤ multiplier * ((G.packet i sign).source q).cost z) →
        Φ * B.x i z ≤ multiplier * ((G.packet i sign).source q).cost z := by
  have hC0 := A.commonBound_positive
  obtain ⟨δ, T₀, hδ, hT₀1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  have hc₀ : 0 < e / 2 := half_pos he
  have hown := inner_owning_cosine_of_lower Q e he heps
  obtain ⟨Dadj, hDadj, hadj⟩ := exists_adjacent_later_scale_unit G
  obtain ⟨Tj, hTj1, hjoin⟩ := exists_joinCost_ge_affine (F := F) A.commonBound Q.polylogPower hC0
    G.bounds.joinPrecision_positive Dadj |Real.log G.bounds.constant|
  obtain ⟨Sall, hSalleq⟩ : ∃ x : ℝ, x = ∑ r, ∑ l, |F.coefficient r l| := ⟨_, rfl⟩
  have hSall0 : 0 ≤ Sall := by
    rw [hSalleq]; exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  obtain ⟨KT, hKTeq⟩ : ∃ x : ℝ, x = (8 * (1 + Real.exp 1)) ^ m *
      (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound) := ⟨_, rfl⟩
  have hKT0 : 0 ≤ KT := by rw [hKTeq]; positivity
  obtain ⟨Kinv, hKinveq⟩ : ∃ x : ℝ, x = ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹| :=
    ⟨_, rfl⟩
  have hKinv0 : 0 ≤ Kinv := by
    rw [hKinveq]; exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  obtain ⟨εs, hεseq⟩ : ∃ x : ℝ, x = ∑ j, Q.epsilon j := ⟨_, rfl⟩
  obtain ⟨cS, hcSeq⟩ : ∃ x : ℝ, x = min (1 / (24 * KT * Sall * A.commonBound ^ 6 + 1))
      (1 / (32 * A.commonBound ^ 3) ^ 2) := ⟨_, rfl⟩
  have hcSpos : 0 < cS := by rw [hcSeq]; exact lt_min (by positivity) (by positivity)
  have hcS1 : cS ≤ 1 / (24 * KT * Sall * A.commonBound ^ 6 + 1) := by rw [hcSeq]; exact min_le_left _ _
  have hcS2 : cS ≤ 1 / (32 * A.commonBound ^ 3) ^ 2 := by rw [hcSeq]; exact min_le_right _ _
  obtain ⟨T, hTeq⟩ : ∃ x : ℝ, x = max T₀ (-Real.log δ) + 1 := ⟨_, rfl⟩
  have hT₀ : T₀ ≤ T := by rw [hTeq]; have := le_max_left T₀ (-Real.log δ); linarith
  have hTδ : -Real.log δ ≤ T := by rw [hTeq]; have := le_max_right T₀ (-Real.log δ); linarith
  obtain ⟨Lmin, hLmineq⟩ : ∃ x : ℝ, x = max (max 6 (2 * A.commonBound * εs + 2))
      (max Tj (Real.sqrt (2 * (R.taylorOrder + 1) * A.commonBound ^ 5) + 1)) := ⟨_, rfl⟩
  have hL6 : (6 : ℝ) ≤ Lmin := by rw [hLmineq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hLε : 2 * A.commonBound * εs + 2 ≤ Lmin := by
    rw [hLmineq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hLTj : Tj ≤ Lmin := by rw [hLmineq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hLsq : Real.sqrt (2 * (R.taylorOrder + 1) * A.commonBound ^ 5) + 1 ≤ Lmin := by
    rw [hLmineq]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Smin, hSmineq⟩ : ∃ x : ℝ, x = max A.commonBound (1 + 4 * A.commonBound * (1 + Kinv)) + 1 :=
    ⟨_, rfl⟩
  have hSC0 : A.commonBound ≤ Smin := by
    rw [hSmineq]; have := le_max_left A.commonBound (1 + 4 * A.commonBound * (1 + Kinv)); linarith
  have hSsp : 1 + 4 * A.commonBound * (1 + Kinv) ≤ Smin := by
    rw [hSmineq]; have := le_max_right A.commonBound (1 + 4 * A.commonBound * (1 + Kinv)); linarith
  refine ⟨δ, T, Lmin, Smin, cS, acoef, K, hδ,
    by rw [hTeq]; have := le_max_left T₀ (-Real.log δ); linarith, by linarith,
    by have : 0 ≤ 4 * A.commonBound * (1 + Kinv) := by positivity
       linarith,
    hcSpos, hacoefpos, hK, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmech σ hσpos hσbefore hpσ z hz hnz
    hstartMargin herrNear herrB hlog hspeed hgaps Φ multiplier floor mul0 floor0 hfloor hΦ0 hxbig hΦ hL
  have hjp : (G.packet i sign).sourceBand q ≤ p := (G.packet i sign).sourceBand_le q
  have hjσ : (G.packet i sign).sourceBand q ≤ σ := hjp.trans hpσ.le
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hband := (G.packet i sign).source_in_band q hnz
  have hzc : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hroom (s : Bool) (l : Fin m) : ((A.test i).geometry.room s l).start < z.re := by
    rw [(A.test i).geometry.common_start]; exact hzc
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have herrz := herrNear z.re ⟨by linarith, by linarith⟩
    (by linarith [hstartMargin, Real.exp_pos (-z.re)])
  have herr2 : (A.test i).geometry.error.value z.re ≤ 1 / 2 := herrz.trans (min_le_right _ _)
  have herr1 : (A.test i).geometry.error.value z.re ≤ 1 := herr2.trans (by norm_num)
  have hspeedK (l : Fin m) : 1 + 4 * A.commonBound *
      (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤ (A.test i).path.rate l z.re := by
    rw [← hKinveq]; linarith [hspeed l]
  have hspeedK' (l : Fin m) : 4 * A.commonBound *
      (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤ (A.test i).path.rate l z.re := by
    linarith [hspeedK l]
  have hrate1 (l : Fin m) : 1 ≤ (A.test i).path.rate l z.re := by
    have h1 := hspeedK l
    have h2 : 0 ≤ 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) := by
      rw [← hKinveq]; positivity
    linarith
  have hlogε (l : Fin m) : 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog l z.re := by rw [← hεseq]; linarith [hlog l]
  have horderz : Antitone (fun t => (A.test i).path.referenceLog t z.re) :=
    antitone_referenceLog_of_adjacent (A.test i).path z.re (fun t ht => by
      have := hgaps t ⟨t.val + 1, ht⟩ (by change t.val < t.val + 1; omega)
      linarith)
  -- the height is at most one
  have him : |z.im| ≤ 1 := by
    have hw := (A.test i).geometry.angular_width sign ((G.packet i sign).sourceBand q) z hband
    have hΛpos : 0 < (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re := by
      linarith [hrate1 ((G.packet i sign).sourceBand q)]
    calc |z.im| ≤ (A.test i).geometry.constant /
          (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re := hw
      _ ≤ 1 := by rw [div_le_one hΛpos]; linarith [hspeed ((G.packet i sign).sourceBand q)]
  -- the adjacent band scales at the outer index agree up to one unit
  have hΔ : ∀ (j' : Fin m) (hj' : j' < p),
      z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale p z -
        ((A.test i).geometry.determination sign j').scale p z‖ ≤ 1 := by
    intro j' hj' hcol
    have hft : (A.test i).path.referenceLog p z.re ≤ (A.test i).path.referenceLog j' z.re :=
      horderz hj'.le
    have hjc := hjoin (A.test i).geometry hgconst (Q.polylog_bound i) j' z.re hzc
      (hLTj.trans (hlog j'))
    exact hadj i sign j' hj' p le_rfl z hcol ((B.far).packet_ready i z.re (B.ready i z ⟨sign, hz⟩))
      horderz herr1 (by nlinarith [mul_le_mul_of_nonneg_left hft hDadj.le])
  -- the regime split
  by_cases hregime : cS * (A.test i).path.referenceLog p z.re ^ 2 <
      Real.exp ((A.test i).path.referenceLog σ z.re) *
        (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2)
  · -- the large regime: the crude buffer cost
    have hcost := point_cutoff_cost_ge Q hδ hcoeff htail hacoefpos hacoeff hK hsec hmech hσpos
      hσbefore hzo ((B.far).packet_ready i z.re (B.ready i z ⟨sign, hz⟩)) hnz him herrz
      (fun l hl => hT₀.trans (hgaps σ l hl)) horderz
    rcases hL hregime with h | h
    · exact h.trans (mul_le_mul_of_nonneg_left hcost mul0)
    · exact h
  · -- the small regime: the second-order real estimate
    have floor_le := hfloor hregime
    push_neg at hregime
    have hfσ0 : 0 ≤ (A.test i).path.referenceLog σ z.re := by linarith [hlog σ]
    have ht6 : 6 ≤ (A.test i).path.referenceLog p z.re := hL6.trans (hlog p)
    have htpos : 0 < (A.test i).path.referenceLog p z.re := by linarith
    have hΛp := ((A.test i).geometry.real_rate_bounds sign ((G.packet i sign).sourceBand q) p z.re
      (hroom sign _)).1
    have hΛplow : (A.test i).path.referenceLog p z.re / A.commonBound ≤ (A.test i).path.rate p z.re :=
      (div_le_div_of_nonneg_left htpos.le hgC hgconst).trans hΛp
    have hΛσ := rate_le_poly (A.test i).geometry hgconst (Q.polylog_bound i) σ hzc
    have hΛjp : (A.test i).path.rate p z.re ≤
        (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re := by
      rcases eq_or_lt_of_le hjp with h | h
      · rw [h]
      · exact ((A.test i).geometry.real_rate_order sign ((G.packet i sign).sourceBand q)
          ((G.packet i sign).sourceBand q) p z.re (hroom sign _) h).le
    have hΛppos : 0 < (A.test i).path.rate p z.re := by linarith [hrate1 p]
    have hv : |z.im| ≤ A.commonBound ^ 2 / (A.test i).path.referenceLog p z.re := by
      have hw := (A.test i).geometry.angular_width sign ((G.packet i sign).sourceBand q) z hband
      calc |z.im| ≤ (A.test i).geometry.constant /
            (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re := hw
        _ ≤ A.commonBound / (A.test i).path.rate p z.re := div_le_div₀ hC0.le hgconst hΛppos hΛjp
        _ ≤ A.commonBound / ((A.test i).path.referenceLog p z.re / A.commonBound) :=
            div_le_div_of_nonneg_left hC0.le (by positivity) hΛplow
        _ = A.commonBound ^ 2 / (A.test i).path.referenceLog p z.re := by field_simp
    have hΛσpos : 0 < (A.test i).path.rate σ z.re := by linarith [hrate1 σ]
    have hguard := small_regime_height_guard hC0 htpos hfσ0 hΛσpos hΛσ hv
      (by rw [show 2 * (Q.polylogPower + 1) = 2 * Q.polylogPower + 2 by ring]; exact hregime) hcS2
    have hlead := dependent_leading_rate_point hzc hr hσpos hσbefore hδ hcoeff
      (by linarith [hlog σ]) (hspeedK' σ) (fun l hl => hTδ.trans (hgaps σ l hl))
    have hTay := dependent_log_re_quadratic_point Q htaylor hjσ hr hσbefore hband
      (fun v hv hcv => (herrNear v hv hcv).trans ((min_le_right _ _).trans (by norm_num))) hstartMargin
      hguard hδ hcoeff
      hlogε hspeedK (fun c l hcl => hTδ.trans (hgaps c l hcl))
    have hcoefS : F.coefficient r σ ≤ Sall := by
      have h1 : F.coefficient r σ ≤ ∑ l, |F.coefficient r l| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |F.coefficient r l|)
          (fun l _ => abs_nonneg _) (Finset.mem_univ σ))
      have h2 : ∑ l, |F.coefficient r l| ≤ ∑ r, ∑ l, |F.coefficient r l| :=
        Finset.single_le_sum (f := fun r => ∑ l, |F.coefficient r l|)
          (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
      rw [hSalleq]; linarith
    have hprod : (A.test i).path.rate r z.re * (A.test i).path.rate σ z.re ≤
        2 * Sall * A.commonBound ^ 2 * (Real.exp ((A.test i).path.referenceLog σ z.re) *
          (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hlead.2 hΛσpos.le
      have h3 : (A.test i).path.rate σ z.re ^ 2 ≤ A.commonBound ^ 2 *
          (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2) := by
        have := pow_le_pow_left₀ hΛσpos.le hΛσ 2
        rw [mul_pow, ← pow_mul] at this
        rwa [show (Q.polylogPower + 1) * 2 = 2 * Q.polylogPower + 2 by ring] at this
      have hscale : (A.test i).path.scale σ z.re = Real.exp ((A.test i).path.referenceLog σ z.re) := rfl
      rw [hscale] at h1
      have hE := Real.exp_pos ((A.test i).path.referenceLog σ z.re)
      have hc0 : 0 ≤ F.coefficient r σ := hσpos.le
      calc (A.test i).path.rate r z.re * (A.test i).path.rate σ z.re ≤
          2 * F.coefficient r σ * (Real.exp ((A.test i).path.referenceLog σ z.re) *
            (A.test i).path.rate σ z.re) * (A.test i).path.rate σ z.re := h1
        _ = 2 * F.coefficient r σ * Real.exp ((A.test i).path.referenceLog σ z.re) *
            (A.test i).path.rate σ z.re ^ 2 := by ring
        _ ≤ 2 * F.coefficient r σ * Real.exp ((A.test i).path.referenceLog σ z.re) *
            (A.commonBound ^ 2 * (1 + (A.test i).path.referenceLog σ z.re) ^
              (2 * Q.polylogPower + 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 2 * Sall * Real.exp ((A.test i).path.referenceLog σ z.re) *
            (A.commonBound ^ 2 * (1 + (A.test i).path.referenceLog σ z.re) ^
              (2 * Q.polylogPower + 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hE.le
        _ = _ := by ring
    have hv2 : z.im ^ 2 ≤ A.commonBound ^ 4 / (A.test i).path.referenceLog p z.re ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg z.im) hv 2
      have e1 : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
      have e2 : (A.commonBound ^ 2 / (A.test i).path.referenceLog p z.re) ^ 2 =
          A.commonBound ^ 4 / (A.test i).path.referenceLog p z.re ^ 2 := by ring
      rw [e1, e2] at h
      exact h
    have hbig : 2 * ((R.taylorOrder + 1 : ℝ) * A.commonBound) * A.commonBound ^ 4 ≤
        (A.test i).path.referenceLog p z.re ^ 2 := by
      have h0 := Real.sqrt_nonneg (2 * (R.taylorOrder + 1) * A.commonBound ^ 5)
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 * (R.taylorOrder + 1) * A.commonBound ^ 5 by positivity)
      have h1 : Real.sqrt (2 * (R.taylorOrder + 1) * A.commonBound ^ 5) ≤
          (A.test i).path.referenceLog p z.re := by linarith [hlog p]
      have h2 := pow_le_pow_left₀ h0 h1 2
      rw [hsq] at h2
      have e : 2 * ((R.taylorOrder + 1 : ℝ) * A.commonBound) * A.commonBound ^ 4 =
          2 * (R.taylorOrder + 1) * A.commonBound ^ 5 := by ring
      rw [e]; exact h2
    have herrT := small_regime_taylor_error (D := (R.taylorOrder + 1 : ℝ) * A.commonBound) hC0 htpos
      hKT0 hSall0 (by positivity) (by linarith [hrate1 r]) hΛσpos.le hprod hv2 hregime hcS1
      hcSpos.le hbig
    have hreal : (A.test i).path.referenceLog r z.re - 1 ≤
        (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re := by
      have h1 := (abs_le.mp hTay).1
      rw [hKTeq] at herrT
      linarith
    have hj0 : 0 < ((G.packet i sign).sourceBand q).val := by
      have : r.val < ((G.packet i sign).sourceBand q).val := hrj; omega
    have hheight := (signedHeight_positive_of_nonroot (A.test i).geometry hj0 hband).le
    obtain ⟨outer, inner⟩ := hΦ (not_lt.mpr hregime)
    have base := cutoff_gt_small_baseline_of_scales Q B hmech hz hnz herr2 herrB ht6 hrate1 hΔ hreal hc₀
      (fun l hl hlp => hown i sign _ z (lt_of_le_of_lt (hlater l hl) hlp) hband hheight
        (Q.source_owned i sign q z (lt_of_le_of_lt (hlater l hl) hlp) hzo hnz) herr2)
      hxbig hΦ0 floor0 outer inner
    let src := (G.packet i sign).source q
    have ready := B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩)
    have cost := src.cost_comparison z hband ready hnz
    change src.mechanism = _ at hmech
    rw [hmech] at cost
    have base0 : 0 ≤ (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
      rw [cutoff_baseline_eq_option]
      let D := (A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)
      cases hnode : cosineNode with
      | none => exact (Real.exp_pos _).le
      | some l =>
        have hjl := hlater l hnode
        have pos : 0 < (D.scale l z).re := scale_re_pos_on_band (A.test i).geometry hjl hband
        rw [BandDetermination.scale, Complex.exp_re] at pos
        exact mul_nonneg (Real.exp_pos _).le ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp pos).le
    exact base.trans ((mul_le_mul_of_nonneg_right floor_le base0).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left cost mul0))

set_option maxHeartbeats 6000000 in
theorem exists_cutoff_gt_engine_of_lower_scaled (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (htaylor : 1 ≤ R.taylorOrder) (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∃ (δ T Lmin Smin cS acoef K : ℝ), 0 < δ ∧ 1 ≤ T ∧ 1 ≤ Lmin ∧ 1 ≤ Smin ∧
      0 < cS ∧ 0 < acoef ∧ 1 < K ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ σ : Fin m, 0 < F.coefficient r σ → (∀ l, l < σ → F.coefficient r l = 0) → p < σ →
        ∀ z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ((G.packet i sign).source q).value z ≠ 0 →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        (∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
          (A.test i).geometry.error.value v ≤ min δ (1 / 2)) →
        B.error.value z.re ≤ 1 →
        (∀ l, Lmin ≤ (A.test i).path.referenceLog l z.re) →
        (∀ l, Smin ≤ (A.test i).path.rate l z.re) →
        (∀ c l : Fin m, c < l →
          T ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) →
        ∀ Φ multiplier floor : ℝ, 0 ≤ multiplier → 0 ≤ floor →
        (¬ (cS * (A.test i).path.referenceLog p z.re ^ 2 <
            Real.exp ((A.test i).path.referenceLog σ z.re) *
              (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2)) →
          floor ≤ multiplier * ((G.packet i sign).source q).costLower) →
        0 ≤ Φ → 2 * (2 + |B.sideWeight| * (m : ℝ)) ≤ B.x i z →
        (∀ t : Fin m, t < p → Φ * cutoffGtSmallConstant (e / 2) *
          (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
            floor * Real.exp ((A.test i).path.referenceLog t z.re -
              (A.test i).path.referenceLog p z.re)) →
        (cS * (A.test i).path.referenceLog p z.re ^ 2 <
            Real.exp ((A.test i).path.referenceLog σ z.re) *
              (1 + (A.test i).path.referenceLog σ z.re) ^ (2 * Q.polylogPower + 2) →
          Φ * B.x i z ≤ multiplier * Real.exp (Real.log G.sourcePrecision +
            (acoef * (A.test i).path.scale σ z.re /
                (2 * (A.commonBound + 1) *
                  (1 + (A.test i).path.referenceLog σ z.re) ^ (Q.bufferPower + 5)) -
              (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
            (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog σ z.re + Real.log K)) ∨
          Φ * B.x i z ≤ multiplier * ((G.packet i sign).source q).cost z) →
        Φ * B.x i z ≤ multiplier * ((G.packet i sign).source q).cost z := by
  obtain ⟨δ, T, Lmin, Smin, cS, acoef, K, δ0, T1, L1, S1, cS0, acoef0, K1, paid⟩ :=
    exists_cutoff_gt_engine_of_lower_scaled_of_spare Q B htaylor e he heps
  refine ⟨δ, T, Lmin, Smin, cS, acoef, K, δ0, T1, L1, S1, cS0, acoef0, K1, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmech σ hσpos hσbefore hpσ z hz hnz
    start error proxyError logs rates gaps Φ multiplier floor mul0 floor0 hfloor Φ0 big hΦ large
  refine paid i sign q rule r hrj hr hbefore cosineNode hlater hmech σ hσpos hσbefore hpσ z hz hnz
    start error proxyError logs rates gaps Φ multiplier floor mul0 floor0 hfloor Φ0 big (fun _ => ?_) large
  let P := (A.test i).path
  let j := (G.packet i sign).sourceBand q
  have hrp := hrj.trans_le ((G.packet i sign).sourceBand_le q)
  have started := (G.packet i sign).source_in_band q hnz
  have earlier (t : Fin m) (ht : t < p) : 0 ≤ P.rate t z.re - P.rate p z.re :=
    sub_nonneg.mpr ((A.test i).geometry.real_rate_order sign j t p z.re started.1 ht).le
  have separated (l : Fin m) (hrl : r < l) : 0 ≤ P.referenceLog r z.re - P.referenceLog l z.re :=
    (zero_le_one.trans T1).trans (gaps r l hrl)
  obtain ⟨outer, inner⟩ := cutoff_gt_small_scaleBounds_of_spare (fun t => P.referenceLog t z.re)
    (fun t => P.rate t z.re) hrp (half_pos he) Φ0 earlier hΦ
    (le_mul_of_one_le_right floor0 (by linarith [earlier r hrp])) (fun l hrl _ =>
      le_mul_of_one_le_right floor0 (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (separated l hrl)))
  exact ⟨outer, fun l hnode hlp => inner l (hrj.trans_le (hlater l hnode)) hlp⟩

#print axioms exists_cutoff_gt_engine_of_lower_scaled_of_spare
#print axioms exists_cutoff_gt_engine_of_lower_scaled

end Hilbert16.CleanRoom
