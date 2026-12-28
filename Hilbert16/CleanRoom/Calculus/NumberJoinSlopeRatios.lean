import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.NumberGapWindows
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.JoinRatios
import Hilbert16.Separation.JoinSlopeRatios
import Hilbert16.Separation.SourceWindows
/-! # The large-slope join ratio with a relative gap speed which is a number

The ratio of a selected-join source to a central target of large slope (`exists_large_slope_ratio_join_of_window`)
reads the constant of the members' geometries in its exponent `e^{-C D}/4` only through the backward Grönwall loss of
the outer gap, that is through the relative gap speed. Where that speed is at most a number `N` times the next rate
past a level `L₀` of the next logarithm and of the gap, the exponent is `e^{-N D}/4`
(`exists_large_slope_ratio_join_of_window_of_speed`): the level is reached on the window because the threshold lifts
the target gap above `L₀ e^{C D}`. Source: `02-flags.tex:380–497`; `03-separation.tex:544–548, 617–630, 700–712`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The exponent of the large-slope ratios of selected joins and of cutoffs before the outer index: `e^{-N D}/4` with
`D` the logarithm of the central comparison times the barrier comparison over `ρ`. -/
noncomputable def largeSlopeFactor (N comparison ρ : ℝ) : ℝ :=
  Real.exp (-(N * max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)))) / 4

theorem largeSlopeFactor_pos (N comparison ρ : ℝ) : 0 < largeSlopeFactor N comparison ρ := by
  unfold largeSlopeFactor; positivity

/-- The exponent decreases as the barrier comparison grows. -/
theorem largeSlopeFactor_anti {N comparison comparison' ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 < ρ) (hc : 0 < comparison)
    (hcc : comparison ≤ comparison') :
    largeSlopeFactor N comparison' ρ ≤ largeSlopeFactor N comparison ρ := by
  unfold largeSlopeFactor
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hlog : max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)) ≤
      max 0 (Real.log (proxyCentralComparison comparison' * comparison' / ρ)) := by
    apply max_le_max le_rfl
    apply Real.log_le_log (by have := proxyCentralComparison_pos hc; positivity)
    apply div_le_div_of_nonneg_right _ hρ.le
    exact mul_le_mul (proxyCentralComparison_mono hcc) hcc hc.le
      ((proxyCentralComparison_pos hc).le.trans (proxyCentralComparison_mono hcc))
  have := mul_le_mul_of_nonneg_left hlog hN
  linarith

set_option maxHeartbeats 8000000 in
/-- Large-slope ratio for selected-join sources at central targets, where the relative gap speed of the members is at
most a number `N` times the next rate past a level `L₀` of the next logarithm and of the gap: the exponent is
`e^{-N D}/4`, `D` the logarithm of the central comparison times the barrier comparison over `ρ`; the constants of the
members enter only the threshold. Source: `02-flags.tex:380–497`; `03-separation.tex:544–548, 617–630, 700–712`. -/
theorem exists_large_slope_ratio_join_of_window_of_speed (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, M = 1 ∧ 0 < M ∧
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            Real.exp (largeSlopeFactor N B.comparison ρ * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  have hjp := G.bounds.joinPrecision_positive
  set C0 := A.commonBound with hC0def
  set P := Q.polylogPower with hPdef
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  obtain ⟨farc, _, hcentral⟩ := exists_proxy_central_comparisons_explicit B
  set compc : ℝ := proxyCentralComparison B.comparison with hcompcdef
  have hcompc : 0 < compc := proxyCentralComparison_pos B.comparison_positive
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  set κ : ℝ := Real.exp (-(N * D)) with hκ
  have hκpos : 0 < κ := Real.exp_pos _
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set κC : ℝ := Real.exp (-(C0 * D)) with hκC
  have hκCpos : 0 < κC := Real.exp_pos _
  set L₁ : ℝ := max 0 L₀ / κC with hL₁
  have hL₁0 : 0 ≤ L₁ := div_nonneg (le_max_left _ _) hκCpos.le
  set c : ℝ := κ / 4 with hc
  obtain ⟨Dm, hDm, hunit⟩ := exists_join_adjacent_scale_unit G
  -- scalar thresholds
  obtain ⟨T₁, hT₁1, hT₁⟩ := exists_poly_le_exp_half
    (2 / G.sourcePrecision * (Real.exp 1 * (2 + 2 * C0) * C0)) (2 / G.sourcePrecision *
      (Real.exp 1 * (2 + 2 * C0) * εs)) (P + 1)
  obtain ⟨T₂, hT₂1, hT₂⟩ := exists_exp_half_le_scaled_exp_div_of_polylog C0 1 P hC0 one_pos
  obtain ⟨T₄, hT₄1, hT₄⟩ := exists_exp_div_pow_ge_affine G.bounds.joinPrecision 1 (2 * Dm)
    |Real.log G.bounds.constant| 0 hjp one_pos
  set T₃ : ℝ := 4 * (2 / G.sourcePrecision * (2 + W' * (m : ℝ))) with hT₃
  -- real-time floor for the absolute errors
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor (combineCoupledFarThreshold far farc) (max Ue Ub + 1)
  set gapLevel : ℝ := max (max T₁ T₃) 1 / κ with hgapLevel
  set level : ℝ := D + max (max 6 (C0 * D + 1)) (max (2 * T₄) T₂) + gapLevel + L₁ + max 0 L₀ with hlevel
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, rfl, one_pos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  rw [show largeSlopeFactor N B.comparison ρ = c from rfl]
  intro i hp a ha hready _ sourceSign q z hz hnz hx t ht hmech
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgapLevel0 : 0 ≤ gapLevel := div_nonneg (le_trans zero_le_one (le_max_right _ _)) hκpos.le
  have hL₀0 : 0 ≤ max 0 L₀ := le_max_left _ _
  have hlevelD : D + 6 ≤ level := by
    have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
    have := le_max_left (6:ℝ) (C0 * D + 1)
    linarith
  -- the target
  have hadom : a ∈ B.domain i := ha.1
  obtain ⟨asign, hasign⟩ := hadom
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re :=
    (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue Ub + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a ha hrBase.2).1
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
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
  have hxz := B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
    have hxz' : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re := hxz
    have h0 : ρ * ((A.test i).path.scale p a.re / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    have h1 : ρ * (A.test i).path.scale p a.re ≤
        compc * (B.comparison * (A.test i).path.scale p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 hcompc.le
      calc ρ * (A.test i).path.scale p a.re =
          compc * (ρ * ((A.test i).path.scale p a.re / compc)) := by field_simp
        _ ≤ _ := this
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison / ρ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hρ]
      simp only [FreePath.scale] at h1
      linarith
    have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
    exact h3.trans (le_max_right _ _)
  have hfpz : level - D ≤ (A.test i).path.referenceLog p z.re := by linarith
  have hgconst := A.geometry_bound i
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ (A.test i).path.referenceLog p z.re := by
    have h1 := le_max_right (6:ℝ) (C0 * D + 1)
    have h2 := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
    have h3 : (A.test i).geometry.constant * D ≤ C0 * D := mul_le_mul_of_nonneg_right hgconst hD0
    linarith
  obtain ⟨hzwin, hposz, hgzC⟩ := source_window (A.test i).geometry hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- the speed number on the window
  have hqp1 : (previousLevel p hp).val + 1 < m := by
    change p.val - 1 + 1 < m; have := p.isLt; omega
  have hqpeq : (⟨(previousLevel p hp).val + 1, hqp1⟩ : Fin m) = p := by
    apply Fin.ext; change p.val - 1 + 1 = p.val; omega
  have hqlt : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  have hgapz : max 0 L₀ ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re -
      (A.test i).path.referenceLog p z.re := by
    have hga := hgapa (previousLevel p hp) p hqlt
    have hC' : κC ≤ Real.exp (-((A.test i).geometry.constant * D)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have h1 : ((A.test i).path.referenceLog (previousLevel p hp) a.re -
        (A.test i).path.referenceLog p a.re) * Real.exp (-((A.test i).geometry.constant * D)) ≤
        (A.test i).path.referenceLog (previousLevel p hp) z.re - (A.test i).path.referenceLog p z.re :=
      hgzC
    have hL₁level : L₁ ≤ level := by
      have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      have := le_max_left (6:ℝ) (C0 * D + 1)
      linarith
    have h2 : L₁ * κC ≤ ((A.test i).path.referenceLog (previousLevel p hp) a.re -
        (A.test i).path.referenceLog p a.re) * Real.exp (-((A.test i).geometry.constant * D)) :=
      mul_le_mul (hL₁level.trans hga) hC' hκCpos.le (by linarith)
    have h3 : L₁ * κC = max 0 L₀ := by rw [hL₁]; exact div_mul_cancel₀ _ hκCpos.ne'
    linarith
  have hspeedwin : ∀ v ∈ Icc z.re a.re,
      ((A.test i).path.rate ⟨p.val - 1, by omega⟩ v - (A.test i).path.rate p v) /
        ((A.test i).path.referenceLog ⟨p.val - 1, by omega⟩ v - (A.test i).path.referenceLog p v) ≤
          N * (A.test i).path.rate p v := by
    intro v hv
    have hv0 : (A.test i).geometry.commonStart < v := hzcommon.trans_le hv.1
    have hfv : L₀ ≤ (A.test i).path.referenceLog p v := by
      have h1 := (referenceLog_strictMonoOn (A.test i).geometry p).monotoneOn hzcommon hv0 hv.1
      have h2 : max 0 L₀ ≤ level - D := by
        have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
        have := le_max_left (6:ℝ) (C0 * D + 1)
        linarith
      linarith [le_max_right 0 L₀]
    have hgv : L₀ ≤ (A.test i).path.referenceLog (previousLevel p hp) v -
        (A.test i).path.referenceLog p v := by
      have h1 := (gap_strictMonoOn (A.test i).geometry hqlt).monotoneOn hzcommon hv0 hv.1
      linarith [le_max_right 0 L₀]
    have h := hspeed i (previousLevel p hp) hqp1 v hv0 (by rw [hqpeq]; exact hfv)
      (by rw [hqpeq]; exact hgv)
    rw [hqpeq] at h
    exact h
  obtain ⟨-, -, hgz⟩ := source_window_of_speed (A.test i).geometry N hN hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp hspeedwin
  -- errors at the source
  have hzu : max Ue Ub ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have herrBz : B.error.value z.re ≤ 1 := (hUb z.re ((le_max_right _ _).trans hzu)).le
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  -- the join index
  have htp : t < p := lt_of_lt_of_le ht ((G.packet i sourceSign).sourceBand_le q)
  have hcollar : z ∈ ((A.test i).geometry.room sourceSign t).collar := by
    have hsupp := ((G.packet i sourceSign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  set ft := (A.test i).path.referenceLog t z.re with hftdef
  set fq := (A.test i).path.referenceLog (previousLevel p hp) z.re with hfqdef
  have htq : t ≤ previousLevel p hp := by
    change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
  have hftq : fq ≤ ft := horderz htq
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  have hg0level : gapLevel ≤ g0 := by
    have := hgapa (previousLevel p hp) p (by change p.val - 1 < p.val; omega)
    have h1 : gapLevel ≤ level := by
      have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      have := le_max_left (6:ℝ) (C0 * D + 1)
      linarith
    exact h1.trans this
  have hgzκ : κ * g0 ≤ fq - fp := by
    have h2 : g0 * Real.exp (-(N * D)) ≤ fq - fp := hgz
    rw [← hκ] at h2
    linarith
  set J := ft - fp with hJ
  have hJκ : κ * g0 ≤ J := by linarith
  have hJbig : max (max T₁ T₃) 1 ≤ J := by
    have : max (max T₁ T₃) 1 = κ * gapLevel := by rw [hgapLevel]; field_simp
    rw [this]
    exact (mul_le_mul_of_nonneg_left hg0level hκpos.le).trans hJκ
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJbig
  have hJT₁ : T₁ ≤ J := ((le_max_left _ _).trans (le_max_left _ _)).trans hJbig
  have hJT₃ : T₃ ≤ J := ((le_max_right _ _).trans (le_max_left _ _)).trans hJbig
  have hcg0 : c * g0 ≤ J / 4 := by rw [hc]; linarith
  have hfp6 : 6 ≤ fp := by
    have := le_max_left (6:ℝ) (C0 * D + 1)
    have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
    linarith
  have hft_ge : fp ≤ ft := horderz htp.le
  -- rate bounds at the source
  have hroom : ∀ s j, ((A.test i).geometry.room s j).start < z.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hzcommon
  have hpolyfix : ∀ x : ℝ, 1 ≤ x → (A.test i).geometry.constant * x *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ C0 * x * (1 + Real.log x) ^ P := by
    intro x hx
    have hlog := Real.log_nonneg hx
    exact mul_le_mul (mul_le_mul_of_nonneg_right hgconst (by linarith))
      (pow_le_pow_right₀ (by linarith) (Q.polylog_bound i)) (pow_nonneg (by linarith) _)
      (mul_nonneg hC0.le (by linarith))
  have hΛt := ((A.test i).geometry.real_rate_bounds sourceSign t t z.re (hroom sourceSign t)).2.trans
    (hpolyfix ft (by linarith))
  have hΛtpos := (A.test i).geometry.rates_positive sourceSign t z.re (hroom sourceSign t)
  have hJt : Real.exp (ft / 2) ≤ (A.test i).path.joinCost t z.re := by
    have := hT₂ ft ((A.test i).path.rate t z.re) (by
      have := le_max_right (2 * T₄) T₂
      have := le_max_right (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      linarith) hΛtpos hΛt
    simpa [FreePath.joinCost, FreePath.scale] using this
  have hgapt := ((A.test i).geometry.real_gap_bounds sourceSign t t p z.re (hroom sourceSign t) htp).2.trans
    (hpolyfix J hJ1)
  -- the adjacent difference
  have hΔ : ‖((A.test i).geometry.determination sourceSign
      ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
      ((A.test i).geometry.determination sourceSign t).scale p z‖ ≤ 1 := by
    apply hunit i sourceSign t htp z hcollar
      ((B.far).packet_ready i z.re (B.ready i z hzfull)) horderz (by linarith)
    have hT4 := hT₄ (fp / 2) (by
      have := le_max_left (2 * T₄) T₂
      have := le_max_right (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      linarith)
    simp only [pow_zero, mul_one, div_one, one_mul] at hT4
    have hexp : Real.exp (fp / 2) ≤ (A.test i).path.joinCost t z.re :=
      (Real.exp_le_exp.mpr (by linarith)).trans hJt
    have := mul_le_mul_of_nonneg_left hexp hjp.le
    linarith
  -- the two scalar conditions
  have hΦ0 : 0 ≤ Real.exp (c * g0) := (Real.exp_pos _).le
  have hΦ : Real.exp (c * g0) ≤ Real.exp (J / 4) := Real.exp_le_exp.mpr hcg0
  have hεt : (A.test i).geometry.epsilon t ≤ εs := by
    rw [Q.epsilon_fixed i t]
    exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ t)
  have hlogJ : 1 + Real.log J ≤ J := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < J)]
  have hpowJ : J * (1 + Real.log J) ^ P ≤ J ^ (P + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg hJ1]) hlogJ P)
      (by linarith)
  have hcond₁ : Real.exp (c * g0) * (Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
      ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
      G.sourcePrecision / 2 * Real.exp (ft - fp) := by
    have hK : Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) ≤ Real.exp 1 * (2 + 2 * C0) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    have hT : (A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
        εs + C0 * J ^ (P + 1) := by
      have := mul_le_mul_of_nonneg_left hpowJ hC0.le
      nlinarith
    have hTpos : 0 ≤ (A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroom sourceSign t) htp
      linarith [(A.test i).geometry.epsilon_positive t]
    have hprod : Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        Real.exp 1 * (2 + 2 * C0) * (εs + C0 * J ^ (P + 1)) :=
      mul_le_mul hK hT hTpos (by positivity)
    have hpoly := hT₁ J hJT₁
    have hpoly' : Real.exp 1 * (2 + 2 * C0) * (εs + C0 * J ^ (P + 1)) ≤
        G.sourcePrecision / 2 * Real.exp (J / 2) := by
      have heq : Real.exp 1 * (2 + 2 * C0) * (εs + C0 * J ^ (P + 1)) =
          G.sourcePrecision / 2 * (2 / G.sourcePrecision * (Real.exp 1 * (2 + 2 * C0) * C0) *
            J ^ (P + 1) + 2 / G.sourcePrecision * (Real.exp 1 * (2 + 2 * C0) * εs)) := by
        field_simp; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    have hsplit : Real.exp (J / 4) * Real.exp (J / 2) ≤ Real.exp J := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ Real.exp (J / 4) * (G.sourcePrecision / 2 * Real.exp (J / 2)) :=
          mul_le_mul hΦ (hprod.trans hpoly') (mul_nonneg (mul_nonneg (Real.exp_pos 1).le
            (by linarith [(A.test i).geometry.constant_positive])) hTpos) (Real.exp_pos _).le
      _ = G.sourcePrecision / 2 * (Real.exp (J / 4) * Real.exp (J / 2)) := by ring
      _ ≤ G.sourcePrecision / 2 * Real.exp J := mul_le_mul_of_nonneg_left hsplit (by positivity)
  have hcond₂ : Real.exp (c * g0) * (2 + |B.sideWeight| * (m : ℝ)) ≤
      G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re := by
    have hsmall : 2 + W' * (m : ℝ) ≤ G.sourcePrecision / 2 * Real.exp (J / 4) := by
      have h1 : 1 + J / 4 ≤ Real.exp (J / 4) := by linarith [Real.add_one_le_exp (J / 4)]
      have h2 : 2 / G.sourcePrecision * (2 + W' * (m : ℝ)) ≤ J / 4 := by rw [hT₃] at hJT₃; linarith
      have h3 : 2 + W' * (m : ℝ) = G.sourcePrecision / 2 *
          (2 / G.sourcePrecision * (2 + W' * (m : ℝ))) := by field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hJt' : Real.exp (J / 4) * Real.exp (J / 4) ≤ (A.test i).path.joinCost t z.re := by
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith)).trans hJt
    calc _ ≤ Real.exp (J / 4) * (G.sourcePrecision / 2 * Real.exp (J / 4)) :=
          mul_le_mul hΦ hsmall (by positivity) (Real.exp_pos _).le
      _ = G.sourcePrecision / 2 * (Real.exp (J / 4) * Real.exp (J / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJt' (by positivity)
  exact join_source_ratio_core B ht hmech hz hnz herrz herrBz hfp6 htp hΔ hΦ0 hcond₁ hcond₂

#print axioms largeSlopeFactor_anti
#print axioms exists_large_slope_ratio_join_of_window_of_speed

end Hilbert16.CleanRoom
