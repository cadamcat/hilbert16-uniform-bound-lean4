import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteBoundedJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteFringeComparisons
import Hilbert16.CleanRoom.Calculus.AngularJoinBaseline
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedJoinRatios
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.GapDynamics
import Hilbert16.Separation.JoinEnvelope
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

set_option maxHeartbeats 16000000 in
/-- Bounded-slope ratio for selected-join sources at preceding-fringe targets, with a factor which reads no constant of
the members' geometries: it is `boundedJoinFactor`, `σ e^{-2(high D + 1)} / (24 e (Σ ε + 2))`, `σ` the source precision and `D` the
logarithm of the fringe comparison times the barrier comparison over `ρ`; the constants enter only the threshold.
Source: `03-separation.tex:535–541, 574–630`. -/
theorem exists_bounded_slope_ratio_join_baseline_of_window_absolute_withOlderFactor_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) {v : ℝ}
    (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v) (controlClock : ClockValuesAtMost Q.far.threshold v)
    {older : ℝ} (older0 : 0 < older)
    (gain : ∀ i (j r : Fin m) (u : ℝ), j < r → (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog r u ≤ (A.test i).path.referenceLog j u →
      older ≤ Real.exp (((A.test i).path.referenceLog j u -
        (A.test i).path.referenceLog r u) / 2)) :
    ∀ ρ high : ℝ, 0 < ρ → 0 < high →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            (if t < previousLevel p hp then older else 1) *
              (boundedJoinFactor 1 B.comparison ρ high (∑ j, Q.epsilon j) *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z) ≤
                (A.test i).path.joinCost t z.re := by
  intro ρ high hρ hhigh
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
  obtain ⟨farc, fClock, _, hfringe⟩ := exists_proxy_fringe_comparisons_absolute_clockWithin Q B proxyClock controlClock
  set compc : ℝ := proxyFringeComparison with hcompcdef
  have hcompc : 0 < compc := proxyFringeComparison_pos
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨K', hK'1, hK'⟩ := exists_mul_polylog_le_exp_half_uniform Pp
  set κ2 : ℝ := Real.exp (-(2 * (high * D + 1))) / 2 with hκ2
  have hκ2pos : 0 < κ2 := by positivity
  set c3 : ℝ := 1 / (εs + 2) with hc3
  have hc3pos : 0 < c3 := by positivity
  set Kt : ℝ := Real.exp 1 * 6 with hKt
  have hKtpos : 0 < Kt := by positivity
  set c : ℝ := (1 : ℝ) * κ2 * c3 / (2 * Kt) with hc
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
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor_clockWithin
    (combineCoupledFarThreshold far farc) (clockValuesAtMost_combine farClock fClock) (max Ue Ub + 1)
  set fLevel : ℝ := max (max 6 (C0 * D + 1)) (max (2 * T₄) (max T₂ (max Tw Ti))) with hfLevel
  have hK'0 : 0 ≤ K' := by linarith
  have hCK0 : 0 ≤ C0 ^ 2 * K' := by positivity
  set gLevel : ℝ := C0 + 1 + Tb + 2 + 2 * (high * D + 1) + C0 ^ 2 * K' with hgLevel
  have hgLevel0 : 0 ≤ gLevel := by positivity
  set level : ℝ := 2 * fLevel + gLevel + Tw with hlevel
  have hf6 : 6 ≤ fLevel := (le_max_left _ _).trans (le_max_left _ _)
  let H := enlargeCoupledFarThresholdClockFree floor level
  refine ⟨H, floorClock.enlargeClockFree _, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  rw [show boundedJoinFactor (1 : ℝ) B.comparison ρ high εs = c from rfl]
  intro i sign hp a ha hready hslope sourceSign q z hz hnz hx t ht hmech
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  have horder2 := Q.second_order i
  -- the target
  have hasign := ha.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue Ub + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hfringe compc le_rfl i sign hp a ha hrBase.2).1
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
    nlinarith
  have hfpz : fpa / 2 ≤ fp := by nlinarith
  have hfpzL : fLevel ≤ fp := by linarith
  have hfpa2 : fpa ≤ 2 * fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * Da + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * Da ≤ C0 * Da := mul_le_mul_of_nonneg_right hgconst hDa0
    have h4 : 2 ≤ fpa := by linarith
    nlinarith
  obtain ⟨hzwin, hposz, _⟩ := source_window (A.test i).geometry hp hDa0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- errors at the source
  have hzu : max Ue Ub ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have herrBz : B.error.value z.re ≤ 1 := (hUb z.re ((le_max_right _ _).trans hzu)).le
  have hstrictz : ∀ {a b : Fin m}, a < b →
      (A.test i).path.referenceLog b z.re < (A.test i).path.referenceLog a z.re :=
    fun hab => referenceLog_lt_of_adjacent (A.test i).path z.re
      (fun j hj => by linarith [hposz j hj]) hab
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  -- the join index
  have htp : t < p := lt_of_lt_of_le ht ((G.packet i sourceSign).sourceBand_le q)
  have htq : t ≤ qq := by change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
  have hcollar : z ∈ ((A.test i).geometry.room sourceSign t).collar := by
    have hsupp := ((G.packet i sourceSign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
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
        nlinarith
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
  -- the join gap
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
  let seamGain := if t < qq then older else 1
  have seamGain0 : 0 ≤ seamGain := by
    dsimp only [seamGain]
    split <;> positivity
  have seamGainBound : seamGain ≤ Real.exp (Δ / 2) := by
    dsimp only [seamGain]
    split
    · exact gain i t qq z.re ‹t < qq› hzcommon (horderz htq)
    · exact hexpΔ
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
  have hmain : (seamGain * κ2) * c3 * (Real.exp g0 / g0') ≤ Real.exp J / ((A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
    have hr := Real.exp_le_exp.mpr hratio
    rw [Real.exp_add, Real.exp_log hκ2pos, Real.exp_sub, Real.exp_log hg0'pos, Real.exp_sub,
      Real.exp_log hgz'pos] at hr
    rw [le_div_iff₀ hdenpos]
    have hJexp : Real.exp J = Real.exp gz * Real.exp Δ := by rw [hJeq, Real.exp_add]
    have hsplitΔ : Real.exp Δ = Real.exp (Δ / 2) * Real.exp (Δ / 2) := by
      rw [← Real.exp_add]; ring_nf
    calc (seamGain * κ2) * c3 * (Real.exp g0 / g0') * ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        (seamGain * κ2) * c3 * (Real.exp g0 / g0') * ((εs + 2) * gz' * Real.exp (Δ / 2)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = seamGain * ((κ2 * (Real.exp g0 / g0')) * gz' * Real.exp (Δ / 2)) := by
          rw [hc3]
          field_simp <;> ring
      _ ≤ seamGain * ((Real.exp gz / gz') * gz' * Real.exp (Δ / 2)) := by
          apply mul_le_mul_of_nonneg_left _ seamGain0
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hgz'pos.le) (Real.exp_pos _).le
      _ = seamGain * (Real.exp gz * Real.exp (Δ / 2)) := by field_simp
      _ ≤ Real.exp J := by
          rw [hJexp, hsplitΔ]
          convert mul_le_mul_of_nonneg_right seamGainBound
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le using 1 <;> ring
  -- scalar conditions
  have hfp6 : 6 ≤ fp := by linarith
  have hft_ge : fp ≤ ft := horderz htp.le
  have hpolyfix : ∀ x : ℝ, 1 ≤ x → (A.test i).geometry.constant * x *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ C0 * x * (1 + Real.log x) ^ Pp := by
    intro x hx
    have hlog := Real.log_nonneg hx
    exact mul_le_mul (mul_le_mul_of_nonneg_right hgconst (by linarith))
      (pow_le_pow_right₀ (by linarith) hPg) (pow_nonneg (by linarith) _)
      (mul_nonneg hC0.le (by linarith))
  have hΛt := ((A.test i).geometry.real_rate_bounds sourceSign t t z.re (hroomz sourceSign t)).2.trans
    (hpolyfix ft (by linarith))
  have hΛtpos := (A.test i).geometry.rates_positive sourceSign t z.re (hroomz sourceSign t)
  have hJt : Real.exp (ft / 2) ≤ (A.test i).path.joinCost t z.re := by
    have := hT₂ ft ((A.test i).path.rate t z.re) (by
      have : T₂ ≤ fLevel := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith) hΛtpos hΛt
    simpa [FreePath.joinCost, FreePath.scale] using this
  have hΔZ : ‖((A.test i).geometry.determination sourceSign
      ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
      ((A.test i).geometry.determination sourceSign t).scale p z‖ ≤ 1 := by
    apply hunit i sourceSign t htp z hcollar
      ((B.far).packet_ready i z.re (B.ready i z hzfull)) horderz (by linarith)
    have hT4 := hT₄ (fp / 2) (by
      have : 2 * T₄ ≤ fLevel := (le_max_left _ _).trans (le_max_right _ _)
      linarith)
    simp only [pow_zero, mul_one, div_one, one_mul] at hT4
    have hexp : Real.exp (fp / 2) ≤ (A.test i).path.joinCost t z.re :=
      (Real.exp_le_exp.mpr (by linarith)).trans hJt
    have := mul_le_mul_of_nonneg_left hexp hjp.le
    linarith
  set Φ := (seamGain * c) * Real.exp g0 / g0' with hΦdef
  have hΦ0 : 0 ≤ Φ := by positivity
  have hΦbound : Φ ≤ ((1 : ℝ) / (2 * Kt)) * (Real.exp J /
      ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
    have heq : Φ = ((1 : ℝ) / (2 * Kt)) * ((seamGain * κ2) * c3 * (Real.exp g0 / g0')) := by
      rw [hΦdef, hc]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  have hcond₁ : Φ * (Real.exp 1 * 6 *
      ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
      (1 : ℝ) / 2 * Real.exp (ft - fp) := by
    have hK : Real.exp 1 * 6 ≤ Kt := le_of_eq hKt.symm
    calc Φ * (Real.exp 1 * 6 *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
        ((1 : ℝ) / (2 * Kt)) * (Real.exp J / ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) *
          (Kt * ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
          apply mul_le_mul hΦbound (mul_le_mul_of_nonneg_right hK hdenpos.le) (by positivity)
            (by positivity)
      _ = (1 : ℝ) / 2 * Real.exp (ft - fp) := by
          rw [hJ]; field_simp
  have hcond₂ : Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
      (1 : ℝ) / 2 * (A.test i).path.joinCost t z.re := by
    have hΛp := ((A.test i).geometry.real_rate_bounds sourceSign p p z.re (hroomz sourceSign p)).2.trans
      (hpolyfix fp (by linarith))
    have hεinvt : 1 / (A.test i).geometry.epsilon t ≤ εinv := by
      rw [Q.epsilon_fixed i t]
      exact Finset.single_le_sum (fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le)
        (Finset.mem_univ t)
    -- `e^J/(ε + J') ≤ e^{-f_p}(Λ_p/ε + 1) J_t`
    have hΛp0 := (A.test i).geometry.rates_positive sourceSign p z.re (hroomz sourceSign p)
    have hJ'0 : 0 ≤ (A.test i).path.rate t z.re - (A.test i).path.rate p z.re := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) htp
      linarith
    have hratioJt : Real.exp J / ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
          Real.exp (-fp) * ((A.test i).path.rate p z.re * εinv + 1) *
            (A.test i).path.joinCost t z.re := by
      have hJt_eq : (A.test i).path.joinCost t z.re = Real.exp ft / (A.test i).path.rate t z.re := rfl
      rw [hJt_eq, div_le_iff₀ hdenpos]
      have hexpJ : Real.exp J = Real.exp (-fp) * Real.exp ft := by
        rw [← Real.exp_add, hJ]; ring_nf
      have hkey : (A.test i).path.rate t z.re ≤ ((A.test i).path.rate p z.re * εinv + 1) *
          ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
        have h1 : (A.test i).path.rate p z.re ≤ (A.test i).path.rate p z.re * εinv *
            (A.test i).geometry.epsilon t := by
          have := mul_le_mul_of_nonneg_left hεinvt hΛp0.le
          rw [mul_one_div, div_le_iff₀ hεt0] at this
          linarith
        have hn1 : 0 ≤ (A.test i).path.rate p z.re * εinv *
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) :=
          mul_nonneg (mul_nonneg hΛp0.le hεinv0) hJ'0
        linarith
      rw [hexpJ]
      have hpos1 : 0 < Real.exp (-fp) * Real.exp ft := by positivity
      calc Real.exp (-fp) * Real.exp ft = Real.exp (-fp) * Real.exp ft /
            (A.test i).path.rate t z.re * (A.test i).path.rate t z.re := by field_simp
        _ ≤ Real.exp (-fp) * Real.exp ft / (A.test i).path.rate t z.re *
            (((A.test i).path.rate p z.re * εinv + 1) * ((A.test i).geometry.epsilon t +
              ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = _ := by ring
    have hsmall : (2 + W' * (m : ℝ)) * ((A.test i).path.rate p z.re * εinv + 1) ≤
        Kt * Real.exp fp := by
      have hTi' := hTi fp (by
        have : Ti ≤ fLevel := (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        linarith)
      have hlogfp := Real.log_nonneg (by linarith : (1:ℝ) ≤ fp)
      have hpoly1 : 1 ≤ fp * (1 + Real.log fp) ^ Pp :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
      have h1 : (A.test i).path.rate p z.re * εinv + 1 ≤ (C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp) := by
        have := mul_le_mul_of_nonneg_right hΛp hεinv0
        linarith
      have h2 : (2 + W' * (m : ℝ)) * ((C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp)) ≤
          Kt * Real.exp fp := by
        have heq : (2 + W' * (m : ℝ)) * ((C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp)) =
            Kt / 2 * ((2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt) * fp * (1 + Real.log fp) ^ Pp) := by
          field_simp
        rw [heq]
        have h3 : (2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt) * fp * (1 + Real.log fp) ^ Pp ≤
            Real.exp fp := by
          have hpos : 0 ≤ fp * (1 + Real.log fp) ^ Pp := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ Kt / 2)
        have hKe : 0 ≤ Kt * Real.exp fp := by positivity
        linarith
      have h0 : 0 ≤ 2 + W' * (m : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_left h1 h0).trans h2
    have hJt0 : 0 ≤ (A.test i).path.joinCost t z.re := (Real.exp_pos _).le.trans hJt
    calc Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
        ((1 : ℝ) / (2 * Kt)) * (Real.exp (-fp) * ((A.test i).path.rate p z.re * εinv + 1) *
          (A.test i).path.joinCost t z.re) * (2 + W' * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hΦbound.trans (mul_le_mul_of_nonneg_left hratioJt
            (by positivity))) (by positivity)
      _ = (1 : ℝ) / (2 * Kt) * Real.exp (-fp) *
          ((2 + W' * (m : ℝ)) * ((A.test i).path.rate p z.re * εinv + 1)) *
            (A.test i).path.joinCost t z.re := by ring
      _ ≤ (1 : ℝ) / (2 * Kt) * Real.exp (-fp) * (Kt * Real.exp fp) *
            (A.test i).path.joinCost t z.re := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) hJt0
      _ = (1 : ℝ) / 2 * (A.test i).path.joinCost t z.re := by
          rw [Real.exp_neg]; field_simp
  calc
    _ = Φ * B.x i z := by dsimp only [Φ, seamGain]; ring
    _ ≤ _ := by
      simpa only [one_mul] using
        join_baseline_ratio_core_absolute (σ := 1) B ht hmech hz hnz herrz herrBz hfp6 htp hΔZ hΦ0 hcond₁ hcond₂


/-- The selected-join baseline with its original comparison factor. -/
theorem exists_bounded_slope_ratio_join_baseline_of_window_absolute_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) {v : ℝ}
    (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v) (controlClock : ClockValuesAtMost Q.far.threshold v) :
    ∀ ρ high : ℝ, 0 < ρ → 0 < high →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            boundedJoinFactor 1 B.comparison ρ high (∑ j, Q.epsilon j) *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                (A.test i).path.joinCost t z.re := by
  simpa only [ite_self, one_mul] using
    exists_bounded_slope_ratio_join_baseline_of_window_absolute_withOlderFactor_clockWithin G Q B far farClock proxyClock controlClock one_pos
      (fun _ _ _ _ _ _ h => Real.one_le_exp (by linarith))

#print axioms exists_bounded_slope_ratio_join_baseline_of_window_absolute_withOlderFactor_clockWithin
#print axioms exists_bounded_slope_ratio_join_baseline_of_window_absolute_clockWithin

end Hilbert16.CleanRoom
