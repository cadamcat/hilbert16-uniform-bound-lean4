import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedJoinRatios
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffSlopeRatios
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GapPersistence
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.SourceWindows
import Hilbert16.Separation.TargetComparisons
/-!
Source-point facts for targets with bounded slope. A bounded drop of the outer
logarithm by `D + log((1+r₀)/r₀)` confines the source to a short backward
window, on which every gap stays above any fixed level and the outer gap
keeps its target value up to `2(high D + 1)`. Source: §3, lines 574–616.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 4000000 in
/-- Source-point facts for bounded-slope targets. -/
theorem exists_bounded_window_level (Q : CoupledQuantitativeControl G) {D high T0 F0 : ℝ}
    (hD : 0 ≤ D) (hhigh : 0 < high) (hT0 : 1 ≤ T0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i (hp : 0 < p.val) (ua uz : ℝ),
      (A.test i).geometry.commonStart < ua → (A.test i).geometry.commonStart < uz →
      L ≤ (A.test i).path.referenceLog p ua →
      (∀ j l : Fin m, j < l →
        L ≤ (A.test i).path.referenceLog j ua - (A.test i).path.referenceLog l ua) →
      precedingSlope (A.test i).path p hp ua ≤ high →
      (A.test i).path.referenceLog p ua - (A.test i).path.referenceLog p uz ≤
        D + Real.log ((1 + precedingSlope (A.test i).path p hp ua) /
          precedingSlope (A.test i).path p hp ua) →
      ua - 1 ≤ uz ∧
        (∀ j l : Fin m, j < l →
          T0 ≤ (A.test i).path.referenceLog j uz - (A.test i).path.referenceLog l uz) ∧
        F0 ≤ (A.test i).path.referenceLog p uz ∧
        precedingGap (A.test i).path p hp ua - 2 * (high * D + 1) ≤
          precedingGap (A.test i).path p hp uz := by
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  set N : ℕ := Pp + 2 with hN
  have hN1 : 1 ≤ N := by omega
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set K3 : ℝ := 2 + |Real.log (C0 ^ 2 * high)| + Pp with hK3
  have hK31 : 1 ≤ K3 := by
    have := abs_nonneg (Real.log (C0 ^ 2 * high))
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  set K4 : ℝ := D + Real.log (1 + C0 ^ 2) + Pp + 1 with hK4
  have hlogC : 0 ≤ Real.log (1 + C0 ^ 2) := Real.log_nonneg (by nlinarith)
  have hK41 : 1 ≤ K4 := by
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  set LT : ℝ := 1 + Real.log T0 with hLT
  have hLT1 : 1 ≤ LT := by have := Real.log_nonneg hT0; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set cw : ℝ := 4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 + 2 * (C0 + 2) * K4 +
    4 * ((N : ℝ) - 1) * C0 ^ 2 * K4 * LT ^ (N - 1) + 1 with hcw
  have hcw1 : 1 ≤ cw := by
    have h1 : 0 ≤ 4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 := by positivity
    have h2 : 0 ≤ 4 * ((N : ℝ) - 1) * C0 ^ 2 * K4 * LT ^ (N - 1) := by
      have : 0 ≤ (N : ℝ) - 1 := by linarith
      positivity
    have h3 : 0 ≤ 2 * (C0 + 2) * K4 := by positivity
    linarith
  obtain ⟨Tw, hTw1, hTw⟩ := exists_polylog_le_self cw (Pp + 1) (by linarith)
  obtain ⟨Tb, hTb1, hTb⟩ := exists_polylog_le_self (C0 ^ 3) Pp (by positivity)
  set L : ℝ := Tw + 2 * F0 + 2 * |F0| + Real.exp (2 * LT) + T0 + Tb + C0 + 4 +
    2 * (high * D + 1) with hL
  have hHD : 0 ≤ high * D := mul_nonneg hhigh.le hD
  have hexpLT : 0 ≤ Real.exp (2 * LT) := (Real.exp_pos _).le
  have hF0 := le_abs_self F0
  have hF0' := neg_abs_le F0
  refine ⟨L, by linarith, ?_⟩
  intro i hp ua uz hua huz hfpa hgapa hslope hdrop
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  have horder2 := Q.second_order i
  -- target data
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j ua - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ ua := by
    intro j hj
    have := hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega)
    linarith
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp ua with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp ua with hg0'
  have hg0L : L ≤ g0 := hgapa qq p hqqp
  have hg01 : 1 ≤ g0 := by linarith
  have hstarta : ((A.test i).geometry.room true qq).start < ua := by
    rw [(A.test i).geometry.common_start]; exact hua
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order true qq qq p ua hstarta hqqp
    change 0 < (A.test i).path.rate qq ua - (A.test i).path.rate p ua
    linarith
  have hΛpa : 0 < (A.test i).path.rate p ua := rate_pos_of_commonStart_lt _ p hua
  set r0 := precedingSlope (A.test i).path p hp ua with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p ua := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  set Da := D + Real.log ((1 + r0) / r0) with hDa
  have hlogr0 : 0 ≤ Real.log ((1 + r0) / r0) :=
    Real.log_nonneg (by rw [le_div_iff₀ hr0pos]; linarith)
  have hDa0 : 0 ≤ Da := by linarith
  set fpa := (A.test i).path.referenceLog p ua with hfpadef
  set fp := (A.test i).path.referenceLog p uz with hfpdef
  have hlogf := Real.log_nonneg (by linarith : (1:ℝ) ≤ fpa)
  have hlogslope : Real.log ((1 + r0) / r0) ≤ Real.log (1 + C0 ^ 2) + (Pp + 1) * Real.log fpa :=
    log_one_add_inv_slope_le (A.test i).geometry C0 Pp hgconst hPg hp hua hg01
  have hDaK : Da ≤ K4 * (1 + Real.log fpa) := by
    have h1 : ((Pp : ℝ) + 1) * Real.log fpa ≤ K4 * Real.log fpa :=
      mul_le_mul_of_nonneg_right (by linarith) hlogf
    linarith
  have htw := hTw fpa (by linarith)
  set Y := (1 + Real.log fpa) ^ (Pp + 1) with hY
  have hY1 : 1 + Real.log fpa ≤ Y := by
    rw [hY]; exact le_self_pow₀ (by linarith) (by omega)
  have hYpos : 0 ≤ Y := by positivity
  have hfpa0 : 0 < fpa := by linarith
  have hKY : K4 * (1 + Real.log fpa) ≤ K4 * Y := mul_le_mul_of_nonneg_left hY1 (by linarith)
  have hcwY : cw * Y ≤ fpa := htw
  have hpieces : 0 ≤ 4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 * Y ∧
      0 ≤ 4 * ((N : ℝ) - 1) * C0 ^ 2 * K4 * LT ^ (N - 1) * Y := by
    constructor
    · positivity
    · have : 0 ≤ (N : ℝ) - 1 := by linarith
      positivity
  have hDaY : (C0 + 2) * Da ≤ fpa / 2 := by
    have h1 : (C0 + 2) * Da ≤ (C0 + 2) * (K4 * Y) :=
      mul_le_mul_of_nonneg_left (hDaK.trans hKY) (by linarith)
    have h2 : cw * Y = 4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 * Y + 2 * (C0 + 2) * K4 * Y +
        4 * ((N : ℝ) - 1) * C0 ^ 2 * K4 * LT ^ (N - 1) * Y + Y := by rw [hcw]; ring
    linarith [hpieces.1, hpieces.2]
  have hfpz : fpa / 2 ≤ fp := by nlinarith
  have hfpa2 : fpa ≤ 2 * fp := by linarith
  have hfp0 : 0 < fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * Da + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * Da ≤ C0 * Da := mul_le_mul_of_nonneg_right hgconst hDa0
    nlinarith
  obtain ⟨hzwin, hposz, _⟩ := source_window (A.test i).geometry hp hDa0 hua huz hposa hdrop hwindowfp
  -- window length
  have hwin : uz < ua → ua - uz ≤ (A.test i).geometry.constant * Da / fp := by
    intro hbwd
    have h := referenceLog_sub_ge (A.test i).geometry p huz hbwd.le
    rw [le_div_iff₀ hfp0]
    have h2 : fp / (A.test i).geometry.constant * (ua - uz) ≤ Da := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hgC] at h2
    linarith
  -- all gaps stay above the level
  have hgaps : ∀ j l : Fin m, j < l →
      T0 ≤ (A.test i).path.referenceLog j uz - (A.test i).path.referenceLog l uz := by
    intro j l hjl
    have hga := hgapa j l hjl
    rcases le_or_gt ua uz with hfwd | hbwd
    · rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]; linarith
      · have := (gap_strictMonoOn (A.test i).geometry hjl) hua (hua.trans h) h
        simp only at this
        linarith
    · apply gap_ge_of_window (A.test i).geometry hjl N (hPg.trans (by omega)) hN1 huz hbwd.le hT0 _
        (by linarith)
      have hgaplog : 2 * LT ≤ 1 + Real.log ((A.test i).path.referenceLog j ua -
          (A.test i).path.referenceLog l ua) := by
        have hge : Real.exp (2 * LT) ≤ (A.test i).path.referenceLog j ua -
            (A.test i).path.referenceLog l ua := by linarith
        have := Real.log_le_log (Real.exp_pos _) hge
        rw [Real.log_exp] at this
        linarith
      set Lg := 1 + Real.log ((A.test i).path.referenceLog j ua -
          (A.test i).path.referenceLog l ua) with hLg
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
      have hterm2 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (ua - uz) <
          1 / (2 * LT ^ (N - 1)) := by
        have hN0 : 0 ≤ (N : ℝ) - 1 := by linarith
        have h1 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (ua - uz) ≤
            ((N : ℝ) - 1) * C0 * (C0 * Da / fp) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hgconst hN0) _ (by linarith)
            (mul_nonneg hN0 hC0.le)
          exact (hwin hbwd).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgconst hDa0) hfp0.le)
        have h2 : ((N : ℝ) - 1) * C0 * (C0 * Da / fp) < 1 / (2 * LT ^ (N - 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have heq : ((N : ℝ) - 1) * C0 * (C0 * Da / fp) * (2 * LT ^ (N - 1)) =
              (2 * ((N : ℝ) - 1) * C0 ^ 2 * LT ^ (N - 1) * Da) / fp := by field_simp
          rw [heq, div_lt_one hfp0]
          have hmono : 2 * ((N : ℝ) - 1) * C0 ^ 2 * LT ^ (N - 1) * Da ≤
              2 * ((N : ℝ) - 1) * C0 ^ 2 * LT ^ (N - 1) * (K4 * Y) := by
            apply mul_le_mul_of_nonneg_left (hDaK.trans hKY)
            have : 0 ≤ (N : ℝ) - 1 := by linarith
            positivity
          have h2 : cw * Y = 4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 * Y + 2 * (C0 + 2) * K4 * Y +
              4 * ((N : ℝ) - 1) * C0 ^ 2 * K4 * LT ^ (N - 1) * Y + Y := by rw [hcw]; ring
          have h3 : 0 ≤ 2 * (C0 + 2) * K4 * Y := by positivity
          nlinarith [hpieces.1, hpieces.2]
        linarith
      have hsplit : 1 / LT ^ (N - 1) = 1 / (2 * LT ^ (N - 1)) + 1 / (2 * LT ^ (N - 1)) := by
        field_simp; ring
      change 1 / Lg ^ (N - 1) + ((N : ℝ) - 1) * (A.test i).geometry.constant * (ua - uz) <
        1 / (1 + Real.log T0) ^ (N - 1)
      rw [← hLT, hsplit]
      linarith
  -- the outer gap keeps its value up to the drop
  have hgaplog : 1 + Real.log g0 ≤ K3 * (1 + Real.log fpa) :=
    one_add_log_gap_le (A.test i).geometry C0 high Pp hgconst hPg hhigh hp hua hslope hg01
  have hδ : (A.test i).geometry.constant ^ 2 *
        (1 + Real.log g0) ^ (A.test i).geometry.polylogPower *
          ((A.test i).geometry.constant * Da / fp) +
      (A.test i).geometry.constant ^ 2 * (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower *
        ((A.test i).geometry.constant * Da / fp) ≤ Real.log 2 := by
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
        have h2 : cw * Y = 4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 * Y + 2 * (C0 + 2) * K4 * Y +
            4 * ((N : ℝ) - 1) * C0 ^ 2 * K4 * LT ^ (N - 1) * Y + Y := by rw [hcw]; ring
        have h3 : 0 ≤ 2 * (C0 + 2) * K4 * Y := by positivity
        linarith [hpieces.2]
      have h5 := mul_le_mul_of_nonneg_left h4 hlog2.le
      have h6 : Real.log 2 * ((4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y) =
          4 * C0 ^ 3 * K3 ^ Pp * (K4 * Y) := by field_simp
      linarith
    linarith
  have hbig : ∀ x : ℝ, g0 ≤ x → (A.test i).geometry.constant ^ 3 *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ x := by
    intro x hx
    have hx1 : 1 ≤ x := hg01.trans hx
    have hxT : Tb ≤ x := by linarith
    have hlogx := Real.log_nonneg hx1
    calc (A.test i).geometry.constant ^ 3 * (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤
        C0 ^ 3 * (1 + Real.log x) ^ Pp :=
          mul_le_mul (pow_le_pow_left₀ hgC.le hgconst 3) (pow_le_pow_right₀ (by linarith) hPg)
            (by positivity) (by positivity)
      _ ≤ x := hTb x hxT
  have hr0Da : r0 * Da ≤ high * D + 1 := by
    have h1 : r0 * D ≤ high * D := mul_le_mul_of_nonneg_right hslope hD
    have h2 := mul_log_one_add_div_le_one hr0pos
    have : r0 * Da = r0 * D + r0 * Real.log ((1 + r0) / r0) := by rw [hDa]; ring
    linarith
  have hg2 : 2 + 2 * (g0' / (A.test i).path.rate p ua) * Da ≤ g0 := by
    have : 2 * (g0' / (A.test i).path.rate p ua) * Da = 2 * (r0 * Da) := by rw [hr0eq]; ring
    rw [this]
    linarith
  obtain ⟨hgzdrop, _⟩ := gap_sub_log_speed_window_of_drop (A.test i).geometry hp horder2 hDa0
    hua huz hposa hdrop hwindowfp hg2 hδ hbig
  refine ⟨hzwin, hgaps, by linarith, ?_⟩
  change g0 - 2 * (g0' / (A.test i).path.rate p ua) * Da ≤ _ at hgzdrop
  have : 2 * (g0' / (A.test i).path.rate p ua) * Da ≤ 2 * (high * D + 1) := by
    have : 2 * (g0' / (A.test i).path.rate p ua) * Da = 2 * (r0 * Da) := by rw [hr0eq]; ring
    rw [this]; linarith
  exact le_trans (by linarith) hgzdrop

set_option maxHeartbeats 4000000 in
/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child
lies before the outer index. Source: 03-separation.tex:535–541, 632–700. -/
theorem exists_bounded_slope_ratio_cutoff_lt_of_window (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ high : ℝ, 0 < ρ → 0 < high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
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
              (∀ l, l < child → F.coefficient r l = 0) → child < p →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ high hρ hhigh
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  obtain ⟨farc, _, compc, hcompc, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨δ, T, hδ, hT1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  have hHD : 0 ≤ high * D := mul_nonneg hhigh.le hD0
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + 2 * (high * D + 1) + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_affine acoef (2 * (C0 + 1))
    (2 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) hacoefpos (by positivity)
  obtain ⟨Lw, hLw0, hwindow⟩ := exists_bounded_window_level Q (D := D) (high := high)
    (T0 := T) (F0 := Tf) hD0 hhigh hT1
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δ (1 / 2) by positivity)))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold far farc) (max Ue (Real.log C0) + 1)
  set level : ℝ := Lw + C0 + 1 with hlevel
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, one_pos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchildp
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  have hasign := ha.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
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
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room true qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order true qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  have hg0'1 : 1 ≤ g0' := by
    have hlow := ((A.test i).geometry.real_gap_bounds true qq qq p a.re hstarta hqqp).1
    have : g0 / (A.test i).geometry.constant ≤ g0' := hlow
    have h2 : 1 ≤ g0 / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  have hΛpa : 0 < (A.test i).path.rate p a.re := rate_pos_of_commonStart_lt _ p hacommon
  set r0 := precedingSlope (A.test i).path p hp a.re with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p a.re := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  have hxa : (A.test i).path.scale p a.re * r0 / (1 + r0) / compc ≤ B.x i a :=
    (hfringe compc le_rfl i sign hp a ha hrBase.2).1
  -- the source and the drop
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤
      D + Real.log ((1 + r0) / r0) := by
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
  obtain ⟨hzwin, hgapz, hfpz, hgz⟩ := hwindow i hp a.re z.re hacommon hzcommon (by linarith)
    (fun j l hjl => by linarith [hgapa j l hjl]) hslope hdrop
  -- point controls at the source
  have hzu : max Ue (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by
      have := hgapz j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega)
      linarith)
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  have hcost := point_cutoff_cost_ge Q hδ hcoeff htail hacoefpos hacoeff hK hsec hmech hpositive
    hchildbefore hzo hready_z hnz him herrz (fun l hcl => hgapz child l hcl) horderz
  -- the leading child dominates the outer logarithm and the target gap
  have hchildq : child ≤ qq := by
    change child.val ≤ p.val - 1; have : child.val < p.val := hchildp; omega
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  set fc := (A.test i).path.referenceLog child z.re with hfcdef
  have hfcq : (A.test i).path.referenceLog qq z.re ≤ fc := horderz hchildq
  have hfpc : fp ≤ fc := horderz hchildp.le
  have hgz' : g0 - 2 * (high * D + 1) ≤ (A.test i).path.referenceLog qq z.re - fp := hgz
  have hfp0 : 0 ≤ fp := by
    have := (A.test i).geometry.reference_positive true p p z.re
      (by rw [(A.test i).geometry.common_start]; exact hzcommon)
    linarith
  have hscalar := hTf fc (by linarith)
  have hexpo : g0 + fp + Real.log B.comparison ≤ Real.log G.sourcePrecision +
      (acoef * (A.test i).path.scale child z.re /
          (2 * (A.commonBound + 1) * (1 + fc) ^ (Q.bufferPower + 5)) - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fc + Real.log K) := by
    have hsc : (A.test i).path.scale child z.re = Real.exp fc := rfl
    rw [hsc]
    have habs := le_abs_self (Real.log B.comparison)
    have heq : acoef * Real.exp fc / (2 * (A.commonBound + 1) * (1 + fc) ^ (Q.bufferPower + 5)) =
        acoef * Real.exp fc / (2 * (C0 + 1) * (1 + fc) ^ (Q.bufferPower + 5)) := rfl
    rw [heq]
    linarith
  have hg0'inv : 1 * Real.exp g0 / g0' ≤ Real.exp g0 := by
    rw [one_mul, div_le_iff₀ hg0'pos]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hg0'1
  have hxz0 : 0 ≤ B.x i z := le_trans (mul_pos hρ (B.positive i a ⟨_, hasign⟩)).le hx
  calc 1 * Real.exp g0 / g0' * B.x i z ≤ Real.exp g0 * (B.comparison * Real.exp fp) :=
        mul_le_mul hg0'inv hxz (by positivity) (Real.exp_pos _).le
    _ = Real.exp (g0 + fp + Real.log B.comparison) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hcompB]; ring
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

set_option maxHeartbeats 4000000 in
/-- Bounded central-slope ratio for cutoff sources whose leading child lies before the outer
index. Source: 03-separation.tex:542–543, 632–700. -/
theorem exists_bounded_central_slope_ratio_cutoff_lt_of_window (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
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
              (∀ l, l < child → F.coefficient r l = 0) → child < p →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨δ, T, hδ, hT1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  have hHD : 0 ≤ high * D := mul_nonneg hhigh.le hD0
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + 2 * (high * D + 1) + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_affine acoef (2 * (C0 + 1))
    (2 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) hacoefpos (by positivity)
  obtain ⟨Lw, hLw0, hwindow⟩ := exists_bounded_window_level Q (D := D) (high := high)
    (T0 := T) (F0 := Tf) hD0 hhigh hT1
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δ (1 / 2) by positivity)))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold far farc) (max Ue (Real.log C0) + 1)
  set level : ℝ := Lw + C0 + 1 with hlevel
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, one_pos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i hp a ha hready _ hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchildp
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  obtain ⟨asign, hasign⟩ := ha.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hxa0 := (hcentral i a ha hrBase.2).1
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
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
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room true qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order true qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  have hg0'1 : 1 ≤ g0' := by
    have hlow := ((A.test i).geometry.real_gap_bounds true qq qq p a.re hstarta hqqp).1
    have : g0 / (A.test i).geometry.constant ≤ g0' := hlow
    have h2 : 1 ≤ g0 / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  have hΛpa : 0 < (A.test i).path.rate p a.re := rate_pos_of_commonStart_lt _ p hacommon
  set r0 := precedingSlope (A.test i).path p hp a.re with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p a.re := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  have hxa : (A.test i).path.scale p a.re * r0 / (1 + r0) / compc ≤ B.x i a := by
    have h1 : (A.test i).path.scale p a.re * r0 / (1 + r0) ≤ (A.test i).path.scale p a.re := by
      rw [div_le_iff₀ (by linarith)]
      have := Real.exp_pos ((A.test i).path.referenceLog p a.re)
      change Real.exp _ * r0 ≤ Real.exp _ * (1 + r0)
      nlinarith
    exact (div_le_div_of_nonneg_right h1 hcompc.le).trans hxa0
  -- the source and the drop
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤
      D + Real.log ((1 + r0) / r0) := by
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
  obtain ⟨hzwin, hgapz, hfpz, hgz⟩ := hwindow i hp a.re z.re hacommon hzcommon (by linarith)
    (fun j l hjl => by linarith [hgapa j l hjl]) hslope hdrop
  -- point controls at the source
  have hzu : max Ue (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by
      have := hgapz j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega)
      linarith)
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  have hcost := point_cutoff_cost_ge Q hδ hcoeff htail hacoefpos hacoeff hK hsec hmech hpositive
    hchildbefore hzo hready_z hnz him herrz (fun l hcl => hgapz child l hcl) horderz
  -- the leading child dominates the outer logarithm and the target gap
  have hchildq : child ≤ qq := by
    change child.val ≤ p.val - 1; have : child.val < p.val := hchildp; omega
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  set fc := (A.test i).path.referenceLog child z.re with hfcdef
  have hfcq : (A.test i).path.referenceLog qq z.re ≤ fc := horderz hchildq
  have hfpc : fp ≤ fc := horderz hchildp.le
  have hgz' : g0 - 2 * (high * D + 1) ≤ (A.test i).path.referenceLog qq z.re - fp := hgz
  have hfp0 : 0 ≤ fp := by
    have := (A.test i).geometry.reference_positive true p p z.re
      (by rw [(A.test i).geometry.common_start]; exact hzcommon)
    linarith
  have hscalar := hTf fc (by linarith)
  have hexpo : g0 + fp + Real.log B.comparison ≤ Real.log G.sourcePrecision +
      (acoef * (A.test i).path.scale child z.re /
          (2 * (A.commonBound + 1) * (1 + fc) ^ (Q.bufferPower + 5)) - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fc + Real.log K) := by
    have hsc : (A.test i).path.scale child z.re = Real.exp fc := rfl
    rw [hsc]
    have habs := le_abs_self (Real.log B.comparison)
    have heq : acoef * Real.exp fc / (2 * (A.commonBound + 1) * (1 + fc) ^ (Q.bufferPower + 5)) =
        acoef * Real.exp fc / (2 * (C0 + 1) * (1 + fc) ^ (Q.bufferPower + 5)) := rfl
    rw [heq]
    linarith
  have hg0'inv : 1 * Real.exp g0 / g0' ≤ Real.exp g0 := by
    rw [one_mul, div_le_iff₀ hg0'pos]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hg0'1
  have hxz0 : 0 ≤ B.x i z := le_trans (mul_pos hρ (B.positive i a ⟨_, hasign⟩)).le hx
  calc 1 * Real.exp g0 / g0' * B.x i z ≤ Real.exp g0 * (B.comparison * Real.exp fp) :=
        mul_le_mul hg0'inv hxz (by positivity) (Real.exp_pos _).le
    _ = Real.exp (g0 + fp + Real.log B.comparison) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hcompB]; ring
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_bounded_window_level
#print axioms Hilbert16.Separation.exists_bounded_slope_ratio_cutoff_lt_of_window
#print axioms Hilbert16.Separation.exists_bounded_central_slope_ratio_cutoff_lt_of_window
