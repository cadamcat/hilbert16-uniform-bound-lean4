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
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberCutoffEqLarge
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffSlopeRatios
import Hilbert16.Separation.GapPersistence
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterLeadingCutoffs
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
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

set_option maxHeartbeats 16000000 in
/-- Large-slope ratio at central targets for cutoff sources whose leading child is the outer index, with its exponent
displayed: `largeCutoffEqFactor`, for a given common lower bound `acoef` of the positive coefficients.
Source: `03-separation.tex:544–548, 632–712`. -/
theorem exists_large_slope_ratio_cutoff_eq_of_window_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) {v : ℝ}
    (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v) (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, M = 1 ∧ 0 < M ∧
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → child = p →
            Real.exp (largeCutoffEqFactor B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|) *
              precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  obtain ⟨farc, fClock, _, hcentral⟩ := exists_proxy_central_comparisons_explicit_clockWithin B proxyClock
  set compc : ℝ := proxyCentralComparison B.comparison with hcompcdef
  have hcompc : 0 < compc := proxyCentralComparison_pos B.comparison_positive
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  have hC0D : 0 ≤ C0 * D := mul_nonneg hC0.le hD0
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set δt : ℝ := 1 / (2 * (|Q.sideWeight| * (m : ℝ) + 1)) with hδt
  have hδtpos : 0 < δt := by positivity
  have hδsmall : |Q.sideWeight| * (m : ℝ) * δt ≤ 1 / 2 := by
    rw [hδt, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ |Q.sideWeight| * (m : ℝ) := by positivity
    nlinarith
  obtain ⟨T, hT1, htail⟩ := exists_point_tail_level Q hδtpos
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  obtain ⟨Dadj, hDadj, hadj⟩ := exists_adjacent_later_scale_unit G
  obtain ⟨Tj, hTj1, hjoin⟩ := exists_joinCost_ge_affine (F := F) C0 Pp hC0
    G.bounds.joinPrecision_positive Dadj |Real.log G.bounds.constant|
  set N : ℕ := Pp + 2 with hN
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set E0 : ℝ := (1 + W' * (m : ℝ)) * 2 with hE0
  have hE00 : 0 ≤ E0 := by positivity
  set Sall : ℝ := ∑ r, ∑ l, |F.coefficient r l| with hSall
  have hSall0 : 0 ≤ Sall := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  set c : ℝ := acoef * ρ / (4 * compc * (Sall + 1)) with hc
  have hcpos : 0 < c := by positivity
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_affine acoef (4 * (C0 + 1))
    (1 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) hacoefpos (by positivity)
  set LT : ℝ := 1 + Real.log T with hLT
  have hLT1 : 1 ≤ LT := by have := Real.log_nonneg hT1; linarith
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δt (1 / 2) by positivity)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin
    (combineCoupledFarThreshold far farc) (clockValuesAtMost_combine farClock fClock) (max (max Ue Ub) (Real.log C0) + 1)
  set fLevel : ℝ := D + C0 * D + 1 + 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) +
    Tf + Tj + 6 with hfLevel
  set gLevel : ℝ := Real.exp (2 * LT) + T + 1 with hgLevel
  set Xc : ℝ := (4 * c * C0 / acoef + 2 * E0) * compc / ρ + 1 with hXc
  have hXcpos : 0 < Xc := by positivity
  set level : ℝ := fLevel + gLevel + |Real.log Xc| with hlevel
  have hN1 : 1 ≤ N := by omega
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hfLevel0 : D + C0 * D + 1 + Tf + Tj + 6 ≤ fLevel := by
    have : 0 ≤ 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) := by
      have : 0 ≤ (N : ℝ) - 1 := by linarith
      positivity
    linarith
  have hexpLT : 0 ≤ Real.exp (2 * LT) := (Real.exp_pos _).le
  have hgLevel0 : 0 ≤ gLevel := by positivity
  have habsX := abs_nonneg (Real.log Xc)
  let H := enlargeCoupledFarThresholdClockFree floor level
  refine ⟨1, rfl, one_pos, H, floorClock.enlargeClockFree _, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  rw [show largeCutoffEqFactor B.comparison ρ acoef Sall = c from rfl]
  intro i hp a hacentral hready _ sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchildp
  rw [hchildp] at hpositive hchildbefore
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  obtain ⟨asign, hasign⟩ := hacentral.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max (max Ue Ub) (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a hacentral hrBase.2).1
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
  have hordera := antitone_referenceLog_of_adjacent (A.test i).path a.re
    (fun j hj => by linarith [hposa j hj])
  -- the source and the drop of the outer logarithm
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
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
    exact ((Real.le_log_iff_exp_le (by positivity)).mpr h2).trans (le_max_right _ _)
  set fpa := (A.test i).path.referenceLog p a.re with hfpadef
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  have hfpz : fLevel - D ≤ fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * D ≤ C0 * D := mul_le_mul_of_nonneg_right hgconst hD0
    linarith
  obtain ⟨hzwin, hposz, hgz⟩ := source_window (A.test i).geometry hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- point controls at the source
  have hzu : max (max Ue Ub) (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δt (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans
      (hUe z.re ((le_max_left _ _).trans ((le_max_left _ _).trans hzu))).le)
  have herrz1 : (A.test i).geometry.error.value z.re ≤ 1 :=
    herrz.trans ((min_le_right _ _).trans (by norm_num))
  have herrBz : B.error.value z.re ≤ 1 :=
    (hUb z.re ((le_max_right _ _).trans ((le_max_left _ _).trans hzu))).le
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  -- the later gaps of the outer index stay large
  have hgaps : ∀ l, p < l →
      T ≤ (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog l z.re := by
    intro l hcl
    have hga := hgapa p l hcl
    have hTle : T ≤ level := by linarith
    rcases le_or_gt a.re z.re with hfwd | hbwd
    · rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]; linarith
      · have := (gap_strictMonoOn (A.test i).geometry hcl) hacommon (hacommon.trans h) h
        simp only at this
        linarith
    · apply gap_ge_of_window (A.test i).geometry hcl N
        ((Q.polylog_bound i).trans (by omega)) hN1 hzcommon hbwd.le hT1 _ (by linarith)
      have hfz : 0 < fp := by linarith
      have hwin : a.re - z.re ≤ (A.test i).geometry.constant * D / fp := by
        have h := referenceLog_sub_ge (A.test i).geometry p hzcommon hbwd.le
        rw [le_div_iff₀ hfz]
        have h2 : fp / (A.test i).geometry.constant * (a.re - z.re) ≤ D := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hgC] at h2
        linarith
      have hgaplog : 2 * LT ≤ 1 + Real.log ((A.test i).path.referenceLog p a.re -
          (A.test i).path.referenceLog l a.re) := by
        have hge : Real.exp (2 * LT) ≤ (A.test i).path.referenceLog p a.re -
            (A.test i).path.referenceLog l a.re := by linarith
        have := Real.log_le_log (Real.exp_pos _) hge
        rw [Real.log_exp] at this
        linarith
      set Lg := 1 + Real.log ((A.test i).path.referenceLog p a.re -
          (A.test i).path.referenceLog l a.re) with hLg
      have hLgpos : 0 < Lg := by linarith
      have hpowLg : 2 * LT ^ (N - 1) ≤ Lg ^ (N - 1) := by
        have h1 : (2 * LT) ^ (N - 1) ≤ Lg ^ (N - 1) := pow_le_pow_left₀ (by linarith) hgaplog _
        have h2 : 2 * LT ^ (N - 1) ≤ (2 * LT) ^ (N - 1) := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 1 ≤ N - 1 := by omega
          calc (2:ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (N - 1) := pow_le_pow_right₀ (by norm_num) this
        linarith
      have hLTpow : 0 < LT ^ (N - 1) := by positivity
      have hterm1 : 1 / Lg ^ (N - 1) ≤ 1 / (2 * LT ^ (N - 1)) :=
        one_div_le_one_div_of_le (by positivity) hpowLg
      have hterm2 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) <
          1 / (2 * LT ^ (N - 1)) := by
        have hN0 : 0 ≤ (N : ℝ) - 1 := by linarith
        have h1 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) ≤
            ((N : ℝ) - 1) * C0 * (C0 * D / fp) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hgconst hN0) _ (by linarith)
            (mul_nonneg hN0 hC0.le)
          exact hwin.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgconst hD0) hfz.le)
        have h2 : ((N : ℝ) - 1) * C0 * (C0 * D / fp) < 1 / (2 * LT ^ (N - 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have heq : ((N : ℝ) - 1) * C0 * (C0 * D / fp) * (2 * LT ^ (N - 1)) =
              (2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1)) / fp := by field_simp
          rw [heq, div_lt_one hfz]
          linarith
        linarith
      have hsplit : 1 / LT ^ (N - 1) = 1 / (2 * LT ^ (N - 1)) + 1 / (2 * LT ^ (N - 1)) := by
        field_simp; ring
      change 1 / Lg ^ (N - 1) + ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) <
        1 / (1 + Real.log T) ^ (N - 1)
      rw [← hLT, hsplit]
      linarith
  -- the source band, its side expression and the three comparisons
  set j := (G.packet i sourceSign).sourceBand q with hjdef
  have hjp : j ≤ p := (G.packet i sourceSign).sourceBand_le q
  have hj0 : 0 < j.val := by have : r.val < j.val := hrj; omega
  have hrp : r < p := lt_of_lt_of_le hrj hjp
  have hstop : j < p → signedHeight sourceSign z <
      ((A.test i).geometry.room sourceSign j).good z.re +
        ((A.test i).geometry.room sourceSign j).collarWidth z.re :=
    fun hj => Q.source_owned i sourceSign q z hj hzo hnz
  have hside := (activeSource_below_own_side Q hzo hnz).le
  set S := (((A.test i).geometry.determination sourceSign j).scale p z).re -
    (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
      (((A.test i).geometry.determination sourceSign j).scale l z).re with hSdef
  have hdep := dependent_log_ge_outer_side_expression Q hband hjp him hr hrp hpositive hchildbefore
  have hΔ : ∀ (l : Fin m), p ≤ l → ∀ (t : Fin m) (ht : t < p),
      z ∈ ((A.test i).geometry.room sourceSign t).collar →
      ‖((A.test i).geometry.determination sourceSign
          ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht) p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sourceSign t).scale l z‖ ≤ 1 := by
    intro l hpl t ht hcol
    have hft : fp ≤ (A.test i).path.referenceLog t z.re := horderz ht.le
    have hjc := hjoin (A.test i).geometry hgconst (Q.polylog_bound i) t z.re hzcommon (by linarith)
    exact hadj i sourceSign t ht l hpl z hcol hready_z horderz herrz1
      (by nlinarith [mul_le_mul_of_nonneg_left hft hDadj.le])
  have hbar := proxy_barrier_le_own_side_expression B hjp hz hband hstop herrz1 herrBz
    (by linarith) zero_le_one hΔ
  have hbuf := outer_side_expression_ge_buffer Q htail hδtpos.le hδsmall hjp hj0 hband hside hstop
    herrz hgaps
  have hcost := cutoff_cost_ge_of_log_lower Q hK hsec hmech hchildbefore hready_z hnz herrz1
    horderz hdep
  -- arithmetic
  set ap := F.coefficient r p with hapdef
  have hap : acoef ≤ ap := hacoeff r p hpositive
  set buf := (A.test i).path.scale p z.re /
    (2 * (A.commonBound + 1) * (1 + fp) ^ (Q.bufferPower + 5)) with hbufdef
  have hbufpos : 0 < buf := by
    have : 0 < 1 + fp := by linarith
    exact div_pos (Real.exp_pos _) (by positivity)
  have hS : buf ≤ S := hbuf
  have hxS : B.x i z ≤ S + E0 := by
    have hB := hbar
    have h1 : (1 + |B.sideWeight| * (m : ℝ)) * (B.error.value z.re + 1) ≤ E0 := by
      rw [hE0]
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hxa0 : 0 < B.x i a := B.positive i a hacentral.1
  have hxzpos : 0 < B.x i z := lt_of_lt_of_le (mul_pos hρ hxa0) hx
  -- the outer scale at the target dominates the gap
  have hexpfpa : Xc ≤ Real.exp fpa := by
    have h1 : Real.log Xc ≤ fpa := by linarith [le_abs_self (Real.log Xc)]
    calc Xc = Real.exp (Real.log Xc) := (Real.exp_log hXcpos).symm
      _ ≤ Real.exp fpa := Real.exp_le_exp.mpr h1
  set qq := previousLevel p hp with hqq
  have hrqq : r ≤ qq := by change r.val ≤ p.val - 1; have : r.val < p.val := hrp; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  have hfpa0 : 0 ≤ fpa := by linarith
  have hg0le : g0 ≤ Sall * Real.exp fpa + C0 := by
    have h1 : g0 ≤ (A.test i).path.referenceLog qq a.re := by
      change (A.test i).path.referenceLog qq a.re - fpa ≤ _; linarith
    have h2 : (A.test i).path.referenceLog qq a.re ≤ (A.test i).path.referenceLog r a.re :=
      hordera hrqq
    have h3 := referenceLog_dependent_le_outer_scale i hacommon hr hchildbefore
      (fun l hpl => hordera hpl)
    have h4 : ∑ l, |F.coefficient r l| ≤ Sall :=
      Finset.single_le_sum (f := fun r => ∑ l, |F.coefficient r l|)
        (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
    have h5 : (∑ l, |F.coefficient r l|) * (A.test i).path.scale p a.re ≤
        Sall * Real.exp fpa := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    linarith
  have hxzlower : ρ * (Real.exp fpa / compc) ≤ B.x i z :=
    (mul_le_mul_of_nonneg_left hxa hρ.le).trans hx
  have hcg0 : c * g0 ≤ acoef / 4 * B.x i z + c * C0 := by
    have h1 : c * g0 ≤ c * (Sall + 1) * Real.exp fpa + c * C0 := by
      have := mul_le_mul_of_nonneg_left hg0le hcpos.le
      nlinarith [Real.exp_pos fpa]
    have h2 : c * (Sall + 1) * Real.exp fpa = acoef / 4 * (ρ * (Real.exp fpa / compc)) := by
      rw [hc]; field_simp; try ring
    have h3 := mul_le_mul_of_nonneg_left hxzlower (show 0 ≤ acoef / 4 by positivity)
    linarith
  have hxlarge : 4 * c * C0 / acoef + 2 * E0 ≤ B.x i z := by
    have h1 : (4 * c * C0 / acoef + 2 * E0) * compc / ρ ≤ Real.exp fpa := by linarith
    have h2 : 4 * c * C0 / acoef + 2 * E0 ≤ ρ * (Real.exp fpa / compc) := by
      have h1' := (div_le_iff₀ hρ).mp h1
      have heq : ρ * (Real.exp fpa / compc) = Real.exp fpa * ρ / compc := by ring
      rw [heq, le_div_iff₀ hcompc]
      linarith
    linarith
  have hcC : c * C0 + acoef / 2 * E0 ≤ acoef / 4 * B.x i z := by
    have := mul_le_mul_of_nonneg_left hxlarge (show 0 ≤ acoef / 4 by positivity)
    have heq : acoef / 4 * (4 * c * C0 / acoef + 2 * E0) = c * C0 + acoef / 2 * E0 := by
      field_simp; ring
    linarith
  have hapS : acoef / 2 * (B.x i z - E0) + acoef / 2 * buf ≤ ap * S := by
    have h1 : acoef * S ≤ ap * S := mul_le_mul_of_nonneg_right hap (hbufpos.le.trans hS)
    nlinarith
  have hbufbig : (1 + (Q.bufferPower : ℝ)) * fp + Bc ≤ acoef / 2 * buf := by
    have := hTf fp (by linarith)
    have heq1 : acoef / 2 * buf =
        acoef / 2 * (Real.exp fp / (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5))) := rfl
    have heq2 : acoef / 2 * (Real.exp fp / (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5))) =
        acoef * Real.exp fp / (4 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5)) := by
      rw [show (4 : ℝ) * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5) =
        2 * (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5)) by ring]
      generalize 2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5) = X
      ring
    linarith
  have hlogx : Real.log (B.x i z) ≤ fp + Real.log B.comparison := by
    have h1 := Real.log_le_log hxzpos hxz
    simp only [FreePath.scale] at h1
    rw [Real.log_mul hcompB.ne' (Real.exp_pos _).ne'] at h1
    simp only [Real.log_exp] at h1
    linarith
  have hexpo : c * g0 + Real.log (B.x i z) ≤ Real.log G.sourcePrecision + (ap * S - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fp + Real.log K) := by
    have habs := le_abs_self (Real.log B.comparison)
    rw [hBc] at hbufbig
    nlinarith
  calc Real.exp (c * g0) * B.x i z = Real.exp (c * g0 + Real.log (B.x i z)) := by
        rw [Real.exp_add, Real.exp_log hxzpos]
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

#print axioms exists_large_slope_ratio_cutoff_eq_of_window_explicit_clockWithin

end Hilbert16.CleanRoom
