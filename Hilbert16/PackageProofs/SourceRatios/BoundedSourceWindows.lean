import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.BackwardWindows
import Hilbert16.PackageProofs.SourceRatios.BoundedJoinWindows
import Hilbert16.PackageProofs.SourceRatios.CutoffLtLarge
import Hilbert16.PackageProofs.SourceRatios.GapPersistence
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.SourceWindows
/-!
# Source windows at bounded target slopes

Source: 03-separation.tex:574–632,700–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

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


end Hilbert16.PackageProofs.SourceRatios
