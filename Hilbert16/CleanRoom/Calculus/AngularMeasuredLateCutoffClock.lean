import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCutoffGtBounded
import Hilbert16.CleanRoom.Calculus.AngularMeasuredCutoffBaseline
import Hilbert16.CleanRoom.Calculus.AngularMeasuredCutoffEngine
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedJoinRatios
import Hilbert16.Separation.BoundedWindowFacts
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffGtRegimes
import Hilbert16.Separation.CutoffGtSmall
import Hilbert16.Separation.GapDynamics
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.SourceWindows
/-! # Source ratios with a fixed clock allowance

The source cost is compared on the same readiness inventory. The real
floors and the size constraints on the target use only rate and gap
comparisons. Source: `03-separation.tex:521–795,1335–1427`.
-/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

set_option maxHeartbeats 80000000 in
/-- A late cutoff at bounded slope pays a prescribed source ratio using
only its positive term precision. The rate gap pays the outer cosine and
the extra logarithmic gap pays an inner secondary cosine.
Source: `03-separation.tex:574–616, 640–700`. -/
theorem exists_bounded_cutoff_gt_ratio_core_clockWithin_of_spare (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) {v : ℝ}
    (farClock : ClockValuesAtMost far.threshold v) (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {d d₀ : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀)
    (multiplier : ∀ i sign, Fin (G.packet i sign).sourceCount → ℝ)
    (multiplier_floor : ∀ i sign q, d₀ ≤ multiplier i sign q) :
    ∀ ρ high compc : ℝ, 0 < ρ → 0 < high → 0 < compc →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, (∃ sign, a ∈ coupledDomain (B.narrowing i).geometry sign p) →
          H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
              (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            boundedCutoffGtFactor d compc B.comparison ρ high (∑ j, Q.epsilon j) e *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                multiplier i sourceSign q * ((G.packet i sourceSign).source q).cost z := by
  by_cases hp0 : p.val = 0
  · intro ρ high compc _ _ _
    refine ⟨far, farClock, fun _ _ h => h, ?_⟩
    intro i hp
    exact absurd hp (by omega)
  have htaylor : 1 ≤ R.taylorOrder := le_trans (by norm_num) (Q.taylor_order (Nat.pos_of_ne_zero hp0))
  obtain ⟨δ, Te, Lmin, Smin, cS, acoef, Kl, hδ, hTe1, hL1, hS1, hcS, hacoef, hKl, hengine⟩ :=
    exists_cutoff_gt_engine_of_lower_scaled_of_spare Q B htaylor e he heps
  set Kc : ℝ := cutoffGtSmallConstant (e / 2) with hKcdef
  have hKc : 0 < Kc := cutoffGtSmallConstant_pos (half_pos he)
  intro ρ high compc hρ hhigh hcompc
  have hσ := hd
  have hC0 := A.commonBound_positive
  have hjp := G.bounds.joinPrecision_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  set εinv : ℝ := ∑ j, 1 / Q.epsilon j with hεinv
  have hεinv0 : 0 ≤ εinv := Finset.sum_nonneg fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨K', hK'1, hK'⟩ := exists_mul_polylog_le_exp_half_uniform Pp
  set κ2 : ℝ := Real.exp (-(2 * (high * D + 1))) / 2 with hκ2
  have hκ2pos : 0 < κ2 := by positivity
  set c3 : ℝ := 1 / (εs + 2) with hc3
  have hc3pos : 0 < c3 := by positivity
  set Kt : ℝ := Real.exp 1 * (2 + 2 * C0) with hKt
  have hKtpos : 0 < Kt := by positivity
  set c : ℝ := d * κ2 * c3 / (2 * Kt) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨Dm, hDm, hunit⟩ := exists_join_adjacent_scale_unit G
  set K3 : ℝ := 2 + |Real.log (C0 ^ 2 * high)| + Pp with hK3
  have hK31 : 1 ≤ K3 := by
    have := abs_nonneg (Real.log (C0 ^ 2 * high))
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K4 : ℝ := D + Real.log (1 + C0 ^ 2) + Pp + 1 with hK4
  have hlogC : 0 ≤ Real.log (1 + C0 ^ 2) := Real.log_nonneg (by nlinarith)
  have hK41 : 1 ≤ K4 := by
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Tw, hTw1, hTw⟩ := exists_polylog_le_self
    (4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 + 2 * (C0 + 2) * K4 + 1) (Pp + 1) (by positivity)
  obtain ⟨Tb, hTb1, hTb⟩ := exists_polylog_le_self (C0 ^ 3) Pp (by positivity)
  obtain ⟨T₂, hT₂1, hT₂⟩ := exists_exp_half_le_scaled_exp_div_of_polylog C0 1 Pp hC0 one_pos
  obtain ⟨T₄, hT₄1, hT₄⟩ := exists_exp_div_pow_ge_affine G.bounds.joinPrecision 1 (2 * Dm)
    |Real.log G.bounds.constant| 0 hjp one_pos
  obtain ⟨Ti, hTi1, hTi⟩ := exists_rate_polylog_le_exp
    (2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt + 1) Pp (by positivity)
  let σ₀ := d₀ * G.sourcePrecision
  have σPos : 0 < σ₀ := mul_pos hd₀ G.sourcePrecision_positive
  let spare := max Te (max (C0 * (d / σ₀)) (Real.log (d / σ₀)))
  have spare1 : 1 ≤ spare := hTe1.trans (le_max_left _ _)
  obtain ⟨Lw, hLw0, hwindowlvl⟩ := exists_bounded_window_level Q (D := D) (high := high)
    (T0 := spare) (F0 := 1) hD0 hhigh spare1
  set Kg : ℝ := C0 ^ 2 * high * (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
        2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ))) *
        (1 + Real.log (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
          2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)))) ^ Pp with hKg
  have hlogC1 : 0 ≤ Real.log (1 + C0) := Real.log_nonneg (by linarith)
  have hlogN1 : 0 ≤ Real.log (2 * (Pp + 1 : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (Pp : ℝ) + 1 := by linarith [(Nat.cast_nonneg Pp : (0 : ℝ) ≤ Pp)]
    linarith)
  have hKg0 : 0 ≤ Kg := by
    have hE1 : 1 ≤ 2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
        2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) := by
      have : 0 ≤ 2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) := by positivity
      linarith
    have := Real.log_nonneg hE1
    positivity
  set c' : ℝ := d * κ2 * c3 / (Kc * 2) with hc'
  have hc'pos : 0 < c' := by positivity
  set Cp : ℝ := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  obtain ⟨TL, hTL1, hTL⟩ := exists_large_regime_scalar acoef (2 * (C0 + 1)) (cS / 4) (Kg + 1)
    (Q.bufferPower : ℝ) (Cp + 1 + (Q.bufferPower : ℝ) * Real.log Kl - Real.log (d₀ * G.sourcePrecision) +
      |Real.log (c' * B.comparison)|) (Q.bufferPower + 5) Pp Pp hacoef (by positivity)
      (by positivity) (by positivity)
  obtain ⟨Tx, hTx1, hTx⟩ := exists_exp_div_pow_ge_affine ρ ((1 + high) * C0 * compc) 0
    (2 * (2 + W' * (m : ℝ))) (Pp + 1) hρ (by positivity)
  obtain ⟨Ud, hUd⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δ (1 / 2) by positivity)))
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  set Uf : ℝ := max (max Ue Ub) (max Ud (Real.log (Lmin + Smin))) with hUf
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor_clockWithin far farClock (Uf + 3)
  set fLevel : ℝ := max (max 6 (C0 * D + 1)) (max (2 * T₄) (max T₂ (max Tw Ti))) with hfLevel
  have hK'0 : 0 ≤ K' := by linarith
  have hCK0 : 0 ≤ C0 ^ 2 * K' := by positivity
  set gLevel : ℝ := C0 + 1 + Tb + 2 + 2 * (high * D + 1) + C0 ^ 2 * K' with hgLevel
  have hgLevel0 : 0 ≤ gLevel := by positivity
  set level : ℝ := 2 * fLevel + gLevel + Tw + Lw + 2 * (TL + Tx) with hlevel
  have hTLx : 0 ≤ TL + Tx := by linarith
  have hf6 : 6 ≤ fLevel := (le_max_left _ _).trans (le_max_left _ _)
  let H := enlargeCoupledFarThresholdClockFree floor level
  refine ⟨H, floorClock.enlargeClockFree _, fun i u h => hfloorBase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  rw [show boundedCutoffGtFactor d compc B.comparison ρ high εs e = c' from rfl]
  intro i hp a ha hready hslope hxa sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  obtain ⟨sign, hasign⟩ := ha
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  have horder2 := Q.second_order i
  -- the target
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : Uf + 3 < a.re := hfloor i a.re hastart.le hrFloor
  have hUfU : max Ue Ub ≤ Uf := le_max_left _ _
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hlevel_pos : 0 < level := by linarith
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re :=
    fun j hj => hlevel_pos.trans_le (hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega))
  -- the source point
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  -- the target gap and slope
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room sign qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order sign qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  have hΛpa : 0 < (A.test i).path.rate p a.re := rate_pos_of_commonStart_lt _ p hacommon
  set r0 := precedingSlope (A.test i).path p hp a.re with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p a.re := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  have hg01 : 1 ≤ g0 := by
    have : 1 ≤ gLevel := by
      have : 0 ≤ 2 * (high * D + 1) := by positivity
      linarith
    linarith
  set Da := D + Real.log ((1 + r0) / r0) with hDa
  have hlogr0 : 0 ≤ Real.log ((1 + r0) / r0) :=
    Real.log_nonneg (by rw [le_div_iff₀ hr0pos]; linarith)
  have hDa0 : 0 ≤ Da := by linarith
  -- the drop of the outer logarithm
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ Da := by
    have h0 : ρ * ((A.test i).path.scale p a.re * r0 / (1 + r0) / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    simp only [FreePath.scale] at h0
    have h1 : Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) ≤
        compc * B.comparison * (1 + r0) * Real.exp ((A.test i).path.referenceLog p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ compc * (1 + r0))
      have heq : compc * (1 + r0) * (ρ * (Real.exp ((A.test i).path.referenceLog p a.re) * r0 /
          (1 + r0) / compc)) = Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) := by
        field_simp
      linarith
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison * (1 + r0) / (ρ * r0) := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
    have heq : compc * B.comparison * (1 + r0) / (ρ * r0) =
        (compc * B.comparison / ρ) * ((1 + r0) / r0) := by field_simp
    rw [heq, Real.log_mul (by positivity) (by positivity)] at h3
    have := le_max_right 0 (Real.log (compc * B.comparison / ρ))
    linarith
  set fpa := (A.test i).path.referenceLog p a.re with hfpadef
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  -- the length of the window
  have hlogf := Real.log_nonneg (by linarith : (1:ℝ) ≤ fpa)
  have hlogslope : Real.log ((1 + r0) / r0) ≤ Real.log (1 + C0 ^ 2) + (Pp + 1) * Real.log fpa :=
    log_one_add_inv_slope_le (A.test i).geometry C0 Pp hgconst hPg hp hacommon hg01
  have hDaK : Da ≤ K4 * (1 + Real.log fpa) := by
    have h1 : ((Pp : ℝ) + 1) * Real.log fpa ≤ K4 * Real.log fpa :=
      mul_le_mul_of_nonneg_right (by linarith) hlogf
    linarith
  have htw := hTw fpa (by linarith)
  set Y := (1 + Real.log fpa) ^ (Pp + 1) with hY
  have hY1 : 1 + Real.log fpa ≤ Y := by
    rw [hY]
    exact le_self_pow₀ (by linarith) (by omega)
  have hYpos : 0 ≤ Y := by positivity
  have hfpa0 : 0 < fpa := by linarith
  have hDaY : (C0 + 2) * Da ≤ fpa / 2 := by
    have h1 : (C0 + 2) * Da ≤ (C0 + 2) * (K4 * Y) :=
      mul_le_mul_of_nonneg_left (hDaK.trans (mul_le_mul_of_nonneg_left hY1 (by linarith)))
        (by linarith)
    have h2 : 0 ≤ (4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y := by positivity
    linarith only [h1, h2, htw, hYpos]
  have hC0Da : 0 ≤ C0 * Da := mul_nonneg hC0.le hDa0
  have hfpz : fpa / 2 ≤ fp := by linarith only [hdrop, hDaY, hDa0, hC0Da]
  have hfpzL : fLevel ≤ fp := by linarith
  have hfpa2 : fpa ≤ 2 * fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * Da + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * Da ≤ C0 * Da := mul_le_mul_of_nonneg_right hgconst hDa0
    have h4 : 2 ≤ fpa := by linarith
    linarith only [h3, h4, hDaY, hdrop, hC0Da, hDa0]
  obtain ⟨hzwin, hposz, _⟩ := source_window (A.test i).geometry hp hDa0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- errors at the source
  have hzu : max Ue Ub ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    ((A.geometry_error_bound i z.re (by rw [← (A.test i).geometry_backstep]; exact hzcommon.le)).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have herrBz : B.error.value z.re ≤ 1 := (hUb z.re ((le_max_right _ _).trans hzu)).le
  have hstrictz : ∀ {a b : Fin m}, a < b →
      (A.test i).path.referenceLog b z.re < (A.test i).path.referenceLog a z.re :=
    fun hab => referenceLog_lt_of_adjacent (A.test i).path z.re
      (fun j hj => by linarith [hposz j hj]) hab
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  -- the window comparison of `g - log g'`
  have hr0Da : r0 * Da ≤ high * D + 1 := by
    have h1 : r0 * D ≤ high * D := mul_le_mul_of_nonneg_right hslope hD0
    have h2 := mul_log_one_add_div_le_one hr0pos
    have : r0 * Da = r0 * D + r0 * Real.log ((1 + r0) / r0) := by rw [hDa]; ring
    linarith
  have hgaplog : 1 + Real.log g0 ≤ K3 * (1 + Real.log fpa) :=
    one_add_log_gap_le (A.test i).geometry C0 high Pp hgconst hPg hhigh hp hacommon hslope hg01
  have hδ : (A.test i).geometry.constant ^ 2 *
        (1 + Real.log g0) ^ (A.test i).geometry.polylogPower *
          ((A.test i).geometry.constant * Da / fp) +
      (A.test i).geometry.constant ^ 2 * (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower *
        ((A.test i).geometry.constant * Da / fp) ≤ Real.log 2 := by
    have hfp0 : 0 < fp := by linarith
    have hlogg0 := Real.log_nonneg hg01
    have hbase : 1 ≤ K3 * (1 + Real.log fpa) := one_le_mul_of_one_le_of_one_le hK31 (by linarith)
    have hpow1 : (1 + Real.log g0) ^ (A.test i).geometry.polylogPower ≤
        (K3 * (1 + Real.log fpa)) ^ Pp :=
      (pow_le_pow_left₀ (by linarith) hgaplog _).trans (pow_le_pow_right₀ hbase hPg)
    have hpow2 : (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower ≤
        (K3 * (1 + Real.log fpa)) ^ Pp :=
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hK31) _).trans
        (pow_le_pow_right₀ hbase hPg)
    have hC2 : (A.test i).geometry.constant ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ hgC.le hgconst 2
    have hCD : (A.test i).geometry.constant * Da / fp ≤ 2 * C0 * Da / fpa := by
      rw [div_le_div_iff₀ hfp0 hfpa0]
      have h1 := mul_le_mul_of_nonneg_right hgconst hDa0
      have h2 := mul_le_mul h1 hfpa2 (by linarith) (by positivity)
      linarith
    have hCD0 : 0 ≤ (A.test i).geometry.constant * Da / fp := by positivity
    have hterm : ∀ y : ℝ, 0 ≤ y → y ≤ (K3 * (1 + Real.log fpa)) ^ Pp →
        (A.test i).geometry.constant ^ 2 * y * ((A.test i).geometry.constant * Da / fp) ≤
          C0 ^ 2 * (K3 * (1 + Real.log fpa)) ^ Pp * (2 * C0 * Da / fpa) := by
      intro y hy0 hy
      apply mul_le_mul (mul_le_mul hC2 hy hy0 (by positivity)) hCD hCD0 (by positivity)
    have h1 := hterm _ (by positivity) hpow1
    have h2 := hterm _ (by positivity) hpow2
    have hkey : 2 * (C0 ^ 2 * (K3 * (1 + Real.log fpa)) ^ Pp * (2 * C0 * Da / fpa)) ≤ Real.log 2 := by
      rw [mul_pow]
      have hDaY' : Da * (1 + Real.log fpa) ^ Pp ≤ K4 * Y := by
        have h1 := mul_le_mul_of_nonneg_right hDaK (by positivity : (0:ℝ) ≤ (1 + Real.log fpa) ^ Pp)
        have h2 : K4 * (1 + Real.log fpa) * (1 + Real.log fpa) ^ Pp = K4 * Y := by
          rw [hY, pow_succ]; ring
        linarith
      have heq : 2 * (C0 ^ 2 * (K3 ^ Pp * (1 + Real.log fpa) ^ Pp) * (2 * C0 * Da / fpa)) =
          4 * C0 ^ 3 * K3 ^ Pp * (Da * (1 + Real.log fpa) ^ Pp) / fpa := by
        field_simp; ring
      rw [heq, div_le_iff₀ hfpa0]
      have h3 : 4 * C0 ^ 3 * K3 ^ Pp * (Da * (1 + Real.log fpa) ^ Pp) ≤
          4 * C0 ^ 3 * K3 ^ Pp * (K4 * Y) :=
        mul_le_mul_of_nonneg_left hDaY' (by positivity)
      have h4 : (4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y ≤ fpa := by
        have : 0 ≤ (2 * (C0 + 2) * K4 + 1) * Y := by positivity
        linarith only [htw, this]
      have h5 := mul_le_mul_of_nonneg_left h4 hlog2.le
      have h6 : Real.log 2 * ((4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y) =
          4 * C0 ^ 3 * K3 ^ Pp * (K4 * Y) := by field_simp
      linarith
    linarith
  have hbig : ∀ x : ℝ, g0 ≤ x → (A.test i).geometry.constant ^ 3 *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ x := by
    intro x hx
    have hx1 : 1 ≤ x := hg01.trans hx
    have hxT : Tb ≤ x := by
      have : 0 ≤ 2 * (high * D + 1) := by positivity
      linarith
    have hlogx := Real.log_nonneg hx1
    calc (A.test i).geometry.constant ^ 3 * (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤
        C0 ^ 3 * (1 + Real.log x) ^ Pp :=
          mul_le_mul (pow_le_pow_left₀ hgC.le hgconst 3) (pow_le_pow_right₀ (by linarith) hPg)
            (by positivity) (by positivity)
      _ ≤ x := hTb x hxT
  have hg2 : 2 + 2 * (g0' / (A.test i).path.rate p a.re) * Da ≤ g0 := by
    have : 2 * (g0' / (A.test i).path.rate p a.re) * Da = 2 * (r0 * Da) := by rw [hr0eq]; ring
    rw [this]
    have : 0 ≤ C0 + 1 + Tb := by linarith
    linarith
  obtain ⟨hgzdrop, hwin⟩ := gap_sub_log_speed_window_of_drop (A.test i).geometry hp horder2 hDa0
    hacommon hzcommon hposa hdrop hwindowfp hg2 hδ hbig
  change g0 - Real.log g0' - 2 * (g0' / (A.test i).path.rate p a.re) * Da - Real.log 2 ≤
    ((A.test i).path.referenceLog qq z.re - fp) -
      Real.log ((A.test i).path.rate qq z.re - (A.test i).path.rate p z.re) at hwin
  change g0 - 2 * (g0' / (A.test i).path.rate p a.re) * Da ≤
    (A.test i).path.referenceLog qq z.re - fp at hgzdrop
  set gz := (A.test i).path.referenceLog qq z.re - fp with hgz'
  set gz' := (A.test i).path.rate qq z.re - (A.test i).path.rate p z.re with hgz''
  have hroomz : ∀ s j, ((A.test i).geometry.room s j).start < z.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hzcommon
  have hgz'pos : 0 < gz' := by
    have := (A.test i).geometry.real_rate_order sourceSign qq qq p z.re (hroomz sourceSign qq) hqqp
    linarith
  have h2r : 2 * (g0' / (A.test i).path.rate p a.re) * Da ≤ 2 * (high * D + 1) := by
    have : 2 * (g0' / (A.test i).path.rate p a.re) * Da = 2 * (r0 * Da) := by rw [hr0eq]; ring
    rw [this]; linarith
  have hratio : Real.log κ2 + (g0 - Real.log g0') ≤ gz - Real.log gz' := by
    have h2 : Real.log κ2 = -(2 * (high * D + 1)) - Real.log 2 := by
      rw [hκ2, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  -- the source gap is large
  have hgzbig : C0 + 1 ≤ gz := by
    have : 0 ≤ Tb := by linarith
    linarith
  have hgz'1 : 1 ≤ gz' := by
    have hlowz := ((A.test i).geometry.real_gap_bounds sourceSign qq qq p z.re (hroomz sourceSign qq)
      hqqp).1
    have : gz / (A.test i).geometry.constant ≤ gz' := hlowz
    have h2 : 1 ≤ gz / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  have hgzCK : C0 ^ 2 * K' ≤ gz := by
    have : 0 ≤ Tb := by linarith
    have : 0 ≤ 2 * (high * D + 1) := by positivity
    linarith
  have hCK : (A.test i).geometry.constant * K' ≤ gz' := by
    have hlowz : gz / (A.test i).geometry.constant ≤ gz' :=
      ((A.test i).geometry.real_gap_bounds sourceSign qq qq p z.re (hroomz sourceSign qq) hqqp).1
    refine le_trans ?_ hlowz
    rw [le_div_iff₀ hgC]
    have hcc : (A.test i).geometry.constant * (A.test i).geometry.constant ≤ C0 * C0 :=
      mul_le_mul hgconst hgconst hgC.le hC0.le
    have h1 := mul_le_mul_of_nonneg_right hcc hK'0
    calc (A.test i).geometry.constant * K' * (A.test i).geometry.constant =
        (A.test i).geometry.constant * (A.test i).geometry.constant * K' := by ring
      _ ≤ C0 * C0 * K' := h1
      _ = C0 ^ 2 * K' := by ring
      _ ≤ gz := hgzCK
  -- every earlier index: `e^{J_t}/(ε_t + J'_t)` against the target
  have hmainAll : ∀ t : Fin m, t < p → κ2 * c3 * (Real.exp g0 / g0') ≤
      Real.exp ((A.test i).path.referenceLog t z.re - fp) / ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
    intro t htp
    have htq : t ≤ qq := by change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
    set ft := (A.test i).path.referenceLog t z.re with hftdef
    set fq := (A.test i).path.referenceLog qq z.re with hfqdef
    set Δ := ft - fq with hΔ
    have hΔ0 : 0 ≤ Δ := by have := horderz htq; linarith
    have hspeedt := join_speed_le_preceding (A.test i).geometry htq
      (hK' (A.test i).geometry.polylogPower hPg) hzcommon (fun h => by
        have := hstrictz h; linarith)
    set J := ft - fp with hJ
    have hJeq : J = gz + Δ := by rw [hJ, hgz', hΔ]; ring
    have hJ' : (A.test i).path.rate t z.re - (A.test i).path.rate p z.re =
        ((A.test i).path.rate t z.re - (A.test i).path.rate qq z.re) + gz' := by rw [hgz'']; ring
    have hεt : (A.test i).geometry.epsilon t ≤ εs := by
      rw [Q.epsilon_fixed i t]
      exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ t)
    have hεt0 := (A.test i).geometry.epsilon_positive t
    have hexpΔ : 1 ≤ Real.exp (Δ / 2) := Real.one_le_exp (by linarith)
    have hden : (A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
          (εs + 2) * gz' * Real.exp (Δ / 2) := by
      rw [hJ']
      have h1 : (A.test i).geometry.constant * K' * Real.exp (Δ / 2) ≤ gz' * Real.exp (Δ / 2) :=
        mul_le_mul_of_nonneg_right hCK (by positivity)
      have hGE : 1 ≤ gz' * Real.exp (Δ / 2) := one_le_mul_of_one_le_of_one_le hgz'1 hexpΔ
      have h2 : εs ≤ εs * (gz' * Real.exp (Δ / 2)) := le_mul_of_one_le_right hεs0 hGE
      have h3 : gz' ≤ gz' * Real.exp (Δ / 2) := le_mul_of_one_le_right (by linarith) hexpΔ
      have hεle := hεt
      linarith
    -- `e^J/(ε + J')` against the target `e^{g0}/g0'`
    have hdenpos : 0 < (A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) htp
      linarith
    have hmain : κ2 * c3 * (Real.exp g0 / g0') ≤ Real.exp J / ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
      have hr := Real.exp_le_exp.mpr hratio
      rw [Real.exp_add, Real.exp_log hκ2pos, Real.exp_sub, Real.exp_log hg0'pos, Real.exp_sub,
        Real.exp_log hgz'pos] at hr
      rw [le_div_iff₀ hdenpos]
      have hJexp : Real.exp J = Real.exp gz * Real.exp Δ := by rw [hJeq, Real.exp_add]
      have hsplitΔ : Real.exp Δ = Real.exp (Δ / 2) * Real.exp (Δ / 2) := by
        rw [← Real.exp_add]; ring_nf
      calc κ2 * c3 * (Real.exp g0 / g0') * ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
          κ2 * c3 * (Real.exp g0 / g0') * ((εs + 2) * gz' * Real.exp (Δ / 2)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (κ2 * (Real.exp g0 / g0')) * gz' * Real.exp (Δ / 2) := by
            rw [hc3]; field_simp
        _ ≤ (Real.exp gz / gz') * gz' * Real.exp (Δ / 2) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hgz'pos.le) (by positivity)
        _ = Real.exp gz * Real.exp (Δ / 2) := by field_simp
        _ ≤ Real.exp J := by
            rw [hJexp, hsplitΔ]
            have hEE : Real.exp (Δ / 2) ≤ Real.exp (Δ / 2) * Real.exp (Δ / 2) :=
              le_mul_of_one_le_right (Real.exp_pos _).le hexpΔ
            have := mul_le_mul_of_nonneg_left hEE (Real.exp_pos gz).le
            linarith
    exact hmain
  -- the point facts at the source
  have hzpath : (A.test i).path.start < z.re := (A.test i).geometry.path_start.trans_lt hzcommon
  have hzUf : Uf + 2 < z.re := by linarith
  have herrNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ min δ (1 / 2) := by
    intro v hv hcv
    have hvU : Ud ≤ v := by
      have : Ud ≤ Uf := (le_max_left _ _).trans (le_max_right _ _)
      linarith [hv.1]
    exact (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt hcv).le).trans
      (hUd v hvU).le
  have hexpz : Lmin + Smin ≤ Real.exp z.re := by
    have hLS : 0 < Lmin + Smin := by linarith
    have h1 : Real.log (Lmin + Smin) ≤ z.re := by
      have : Real.log (Lmin + Smin) ≤ Uf := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    calc Lmin + Smin = Real.exp (Real.log (Lmin + Smin)) := (Real.exp_log hLS).symm
      _ ≤ Real.exp z.re := Real.exp_le_exp.mpr h1
  have hlogz : ∀ l, Lmin ≤ (A.test i).path.referenceLog l z.re := by
    intro l
    have hsm : l ≤ (A.test i).path.smallestNode := by
      have := (A.test i).path.smallest_last
      change l.val ≤ (A.test i).path.smallestNode.val; omega
    have h1 := horderz hsm
    have h2 := (A.test i).path.smallest_log z.re hzpath
    simp only at h1
    linarith
  have hspeedz : ∀ l, Smin ≤ (A.test i).path.rate l z.re := fun l => by
    have := path_rate_ge_exp_of_common_start (A.test i).geometry l hzcommon
    linarith
  obtain ⟨_, hgapzT, _, _⟩ := hwindowlvl i hp a.re z.re hacommon hzcommon (by linarith)
    (fun j l hjl => by linarith [hgapa j l hjl]) hslope hdrop
  -- the engine
  set Φ := c' * Real.exp g0 / g0' with hΦdef
  have hΦ0 : 0 ≤ Φ := by positivity
  have hg0C : C0 + 1 ≤ g0 := by
    have h1 : 0 ≤ 2 * (high * D + 1) := by positivity
    have h2 : C0 + 1 ≤ gLevel := by rw [hgLevel]; linarith
    have h3 : gLevel ≤ level := by rw [hlevel]; linarith
    linarith
  have hg0'1 : 1 ≤ g0' := by
    have hlow := ((A.test i).geometry.real_gap_bounds sign qq qq p a.re hstarta hqqp).1
    have : g0 / (A.test i).geometry.constant ≤ g0' := hlow
    have h2 : 1 ≤ g0 / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  have hxbig : 2 * (2 + |B.sideWeight| * (m : ℝ)) ≤ B.x i z := by
    have hΛpoly := rate_le_poly (A.test i).geometry hgconst hPg p hacommon
    have hr0low : 1 / (A.test i).path.rate p a.re ≤ r0 := by
      rw [hr0eq]; exact div_le_div_of_nonneg_right hg0'1 hΛpa.le
    have hfpaTx : Tx ≤ fpa := by linarith
    have h1 := hTx fpa hfpaTx
    simp only [zero_mul, zero_add] at h1
    have hY0 : 0 < C0 * (1 + fpa) ^ (Pp + 1) := by positivity
    have hfrac : 1 / ((1 + high) * C0 * (1 + fpa) ^ (Pp + 1)) ≤ r0 / (1 + r0) := by
      have hinv : 1 / (C0 * (1 + fpa) ^ (Pp + 1)) ≤ r0 :=
        (one_div_le_one_div_of_le hΛpa hΛpoly).trans hr0low
      calc 1 / ((1 + high) * C0 * (1 + fpa) ^ (Pp + 1)) =
            (1 / (C0 * (1 + fpa) ^ (Pp + 1))) / (1 + high) := by
            rw [div_div, mul_comm (C0 * (1 + fpa) ^ (Pp + 1)) (1 + high), mul_assoc]
        _ ≤ r0 / (1 + high) := div_le_div_of_nonneg_right hinv (by linarith)
        _ ≤ r0 / (1 + r0) := div_le_div_of_nonneg_left hr0pos.le (by linarith) (by linarith)
    have hexpected : Real.exp fpa / ((1 + high) * C0 * (1 + fpa) ^ (Pp + 1)) / compc ≤ B.x i a := by
      refine le_trans ?_ hxa
      apply div_le_div_of_nonneg_right _ hcompc.le
      have : (A.test i).path.scale p a.re * r0 / (1 + r0) =
          Real.exp fpa * (r0 / (1 + r0)) := by simp only [FreePath.scale]; ring
      rw [this, div_eq_mul_one_div (Real.exp fpa)]
      exact mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
    have h5 : 2 * (2 + W' * (m : ℝ)) ≤ ρ * (Real.exp fpa / ((1 + high) * C0 * (1 + fpa) ^ (Pp + 1)) /
        compc) := by
      have heq : ρ * (Real.exp fpa / ((1 + high) * C0 * (1 + fpa) ^ (Pp + 1)) / compc) =
          ρ * Real.exp fpa / ((1 + high) * C0 * compc * (1 + fpa) ^ (Pp + 1)) := by
        field_simp
      rw [heq]; linarith
    have := mul_le_mul_of_nonneg_left hexpected hρ.le
    linarith
  have hεtinv : ∀ t : Fin m, 1 ≤ εinv * (A.test i).geometry.epsilon t := by
    intro t
    have hε := (A.test i).geometry.epsilon_positive t
    have h1 : 1 / (A.test i).geometry.epsilon t ≤ εinv := by
      rw [Q.epsilon_fixed i t]
      exact Finset.single_le_sum (fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le)
        (Finset.mem_univ t)
    rw [div_le_iff₀ hε] at h1
    linarith
  have hstartMargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re := by
    have hLS : (2 : ℝ) ≤ Lmin + Smin := by linarith
    have h0 : 0 < Real.log (Lmin + Smin) := Real.log_pos (by linarith)
    have h1 : Real.log (Lmin + Smin) ≤ Uf := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : Real.exp (-z.re) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have gap (t : Fin m) (htp : t < p) :
      Φ * Kc * (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        d * Real.exp ((A.test i).path.referenceLog t z.re - fp) := by
    have hm := hmainAll t htp
    have hroomt : ((A.test i).geometry.room sourceSign t).start < z.re := hroomz sourceSign t
    have hJ'0 : 0 ≤ (A.test i).path.rate t z.re - (A.test i).path.rate p z.re := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re hroomt htp
      linarith
    have hden : 0 < (A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) := by
      have := (A.test i).geometry.epsilon_positive t; linarith
    rw [le_div_iff₀ hden] at hm
    have hJ'1 : 1 ≤ (A.test i).path.rate t z.re - (A.test i).path.rate p z.re := by
      have htq : t ≤ qq := by change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
      have hrq : (A.test i).path.rate qq z.re ≤ (A.test i).path.rate t z.re := by
        rcases eq_or_lt_of_le htq with h | h
        · rw [h]
        · exact ((A.test i).geometry.real_rate_order sourceSign t t qq z.re hroomt h).le
      have : gz' = (A.test i).path.rate qq z.re - (A.test i).path.rate p z.re := hgz''
      linarith
    have h1 : 1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
        2 * ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
      have h3 := (A.test i).geometry.epsilon_positive t
      linarith
    have hfac : Φ * Kc = d * (κ2 * c3 * (Real.exp g0 / g0')) / 2 := by
      rw [hΦdef, hc']; field_simp
    rw [hfac]
    calc d * (κ2 * c3 * (Real.exp g0 / g0')) / 2 *
          (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        d * (κ2 * c3 * (Real.exp g0 / g0')) / 2 *
          (2 * ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = d * (κ2 * c3 * (Real.exp g0 / g0') *
          ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
          field_simp
      _ ≤ d * Real.exp ((A.test i).path.referenceLog t z.re - fp) :=
          mul_le_mul_of_nonneg_left hm hσ.le
  refine hengine i sourceSign q rule r hrj hr hbefore cosineNode hlater hmech child hpositive
    hchildbefore hchildp z hz hnz hstartMargin herrNear herrBz hlogz hspeedz
    (fun j l h => (le_max_left Te _).trans (hgapzT j l h)) Φ
    (multiplier i sourceSign q) σ₀ (hd₀.le.trans (multiplier_floor i sourceSign q)) σPos.le
    (fun _ => mul_le_mul (multiplier_floor i sourceSign q) (G.source_cost i sourceSign q)
      G.sourcePrecision_positive.le (hd₀.le.trans (multiplier_floor i sourceSign q))) hΦ0 hxbig (fun _ => ?_) ?_
  · let P := (A.test i).path
    have hrp := hrj.trans_le ((G.packet i sourceSign).sourceBand_le q)
    have earlier (t : Fin m) (ht : t < p) : 0 ≤ P.rate t z.re - P.rate p z.re :=
      sub_nonneg.mpr ((A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) ht).le
    have speed : d / σ₀ ≤ P.rate r z.re - P.rate p z.re := by
      have lower := ((A.test i).geometry.real_gap_bounds sourceSign r r p z.re (hroomz sourceSign r) hrp).1
      refine le_trans ?_ lower
      apply (le_div_iff₀ hgC).mpr
      have cost := ((le_max_left _ _).trans (le_max_right Te _)).trans (hgapzT r p hrp)
      have main := mul_le_mul_of_nonneg_right hgconst (div_nonneg hd.le σPos.le)
      rw [mul_comm C0] at cost
      linarith
    have outerSpare : d ≤ σ₀ * (1 + (P.rate r z.re - P.rate p z.re)) := by
      rw [mul_comm σ₀]
      apply (div_le_iff₀ σPos).mp
      linarith
    have innerSpare (l : Fin m) (hrl : r < l) : d ≤ σ₀ * Real.exp (P.referenceLog r z.re - P.referenceLog l z.re) := by
      have low := ((le_max_right (C0 * (d / σ₀)) _).trans (le_max_right Te _)).trans (hgapzT r l hrl)
      have gain := Real.exp_le_exp.mpr low
      rw [Real.exp_log (div_pos hd σPos)] at gain
      simpa only [mul_comm] using (div_le_iff₀ σPos).mp gain
    obtain ⟨outer, inner⟩ := cutoff_gt_small_scaleBounds_of_spare (fun t => P.referenceLog t z.re)
      (fun t => P.rate t z.re) hrp (half_pos he) hΦ0 earlier
      (fun t ht => by rw [← hKcdef]; exact gap t ht) outerSpare (fun l hrl _ => innerSpare l hrl)
    exact ⟨outer, fun l hnode hlp => inner l (hrj.trans_le (hlater l hnode)) hlp⟩
  · -- the large regime: the target gap is polylogarithmic in the outer logarithm
    intro hregime
    left
    have hfp1 : 1 ≤ fp := by linarith
    have hg0poly : g0 ≤ Kg * ((1 + fp) * (1 + Real.log (1 + fp)) ^ Pp) :=
      precedingGap_le_polylog_of_drop (A.test i).geometry hp hgconst hPg hhigh hD0 hacommon
        (show (0 : ℝ) ≤ fp by linarith) hg0'1 hslope hdrop
    have ht : TL ≤ 1 + fp := by linarith
    have hfσ0 : 0 ≤ (A.test i).path.referenceLog child z.re := by linarith [hlogz child]
    have hcond : cS / 4 * (1 + fp) ^ 2 ≤ Real.exp ((A.test i).path.referenceLog child z.re) *
        (1 + (A.test i).path.referenceLog child z.re) ^ (2 * Pp + 2) := by
      have h1 : (1 + fp) ^ 2 ≤ 4 * fp ^ 2 := by nlinarith only [hfp1]
      have h2 : cS / 4 * (1 + fp) ^ 2 ≤ cS * fp ^ 2 := by nlinarith only [h1, hcS]
      linarith
    have h := hTL (1 + fp) ((A.test i).path.referenceLog child z.re) ht hfσ0 hcond
    have hsc : (A.test i).path.scale child z.re =
        Real.exp ((A.test i).path.referenceLog child z.re) := rfl
    have hlog1 : 0 ≤ Real.log (1 + fp) := Real.log_nonneg (by linarith)
    have hpos1 : 1 ≤ (1 + Real.log (1 + fp)) ^ Pp := one_le_pow₀ (by linarith)
    have hfpbound : fp ≤ (1 + fp) * (1 + Real.log (1 + fp)) ^ Pp := by
      have := mul_le_mul_of_nonneg_left hpos1 (show (0 : ℝ) ≤ 1 + fp by linarith)
      linarith
    have habs := le_abs_self (Real.log (c' * B.comparison))
    have hexpo : Real.log (c' * B.comparison) + g0 + fp ≤ Real.log (d₀ * G.sourcePrecision) +
        (acoef * (A.test i).path.scale child z.re /
            (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog child z.re) ^
              (Q.bufferPower + 5)) - (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
        (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log Kl) := by
      rw [hsc]
      linarith only [h, hg0poly, hfpbound, habs]
    have hpos2 : 0 < c' * B.comparison := mul_pos hc'pos hcompB
    calc Φ * B.x i z ≤ Φ * (B.comparison * (A.test i).path.scale p z.re) :=
          mul_le_mul_of_nonneg_left hxz hΦ0
      _ ≤ c' * Real.exp g0 * (B.comparison * Real.exp fp) := by
          rw [hΦdef]
          have hg' : c' * Real.exp g0 / g0' ≤ c' * Real.exp g0 :=
            div_le_self (by positivity) hg0'1
          exact mul_le_mul_of_nonneg_right hg' (mul_pos hcompB (Real.exp_pos _)).le
      _ = Real.exp (Real.log (c' * B.comparison) + g0 + fp) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hpos2]; ring
      _ ≤ Real.exp (Real.log (d₀ * G.sourcePrecision) +
          (acoef * (A.test i).path.scale child z.re /
            (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog child z.re) ^
              (Q.bufferPower + 5)) - (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
          (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log Kl)) :=
        Real.exp_le_exp.mpr hexpo
      _ = Real.exp (Real.log d₀ + (Real.log G.sourcePrecision +
          (acoef * (A.test i).path.scale child z.re /
            (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog child z.re) ^
              (Q.bufferPower + 5)) - (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
          (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log Kl))) := by
        rw [Real.log_mul hd₀.ne' G.sourcePrecision_positive.ne']
        congr 1
        ring
      _ = d₀ * Real.exp (Real.log G.sourcePrecision +
          (acoef * (A.test i).path.scale child z.re /
            (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog child z.re) ^
              (Q.bufferPower + 5)) - (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
          (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log Kl)) := by
        rw [Real.exp_add, Real.exp_log hd₀]
      _ ≤ _ := mul_le_mul_of_nonneg_right (multiplier_floor i sourceSign q) (Real.exp_pos _).le

set_option maxHeartbeats 80000000 in
/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child lies beyond the outer index,
with a factor which reads no constant of the members' geometries: `boundedCutoffGtFactor`,
`σ e^{-2(high D + 1)} / (4 (Σ ε + 2) K)`, `K = cutoffGtSmallConstant (e / 2)` the gap constant of the small regime for a
common lower bound `e` of the angles.
Source: `03-separation.tex:574–616, 640–700`. -/
theorem exists_bounded_cutoff_gt_ratio_core_measured_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) {v : ℝ}
    (farClock : ClockValuesAtMost far.threshold v) (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {d d₀ : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀)
    (multiplier : ∀ i sign, Fin (G.packet i sign).sourceCount → ℝ)
    (multiplier_floor : ∀ i sign q, d₀ ≤ multiplier i sign q) :
    ∀ ρ high compc : ℝ, 0 < ρ → 0 < high → 0 < compc →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, (∃ sign, a ∈ coupledDomain (B.narrowing i).geometry sign p) →
          H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
              (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            d ≤ multiplier i sourceSign q * ((G.packet i sourceSign).source q).costLower →
            boundedCutoffGtFactor d compc B.comparison ρ high (∑ j, Q.epsilon j) e *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                multiplier i sourceSign q * ((G.packet i sourceSign).source q).cost z := by
  intro ρ high compc ρ0 high0 comp0
  obtain ⟨H, clock, ready, estimates⟩ := exists_bounded_cutoff_gt_ratio_core_clockWithin_of_spare G Q B
    far farClock e he heps hd hd₀ multiplier multiplier_floor ρ high compc ρ0 high0 comp0
  refine ⟨H, clock, ready, ?_⟩
  intro i hp a ha paid slope comparison sourceSign q z hz start active barrier rule r hrj hr hbefore
    cosineNode hlater hmech child positive leading late _
  exact estimates i hp a ha paid slope comparison sourceSign q z hz start active barrier rule r hrj hr hbefore
    cosineNode hlater hmech child positive leading late

#print axioms exists_bounded_cutoff_gt_ratio_core_clockWithin_of_spare
#print axioms exists_bounded_cutoff_gt_ratio_core_measured_clockWithin

end Hilbert16.CleanRoom
