import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialSixthPowerInnerAllowance
import Hilbert16.ChartRoomContinuation.InitialSixthPowerSideAllowance
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-! # Room allowances at an admissible buffer power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The extra unit of exponent after the side margin supplies one
additional logarithmic factor in the room buffer.
Source: `02-flags.tex:602–630`. -/
theorem initialRoom_rpow_mul_le_buffer {f K : ℝ} {n : ℕ}
    (reference : 1 ≤ f) (powerLower : 2 ≤ K) (buffer : K + 2 ≤ (n : ℝ)) :
    f ^ (K + 1) * (1 + f) ≤ (1 + f) ^ n := by
  have fNonnegative : 0 ≤ f := zero_le_one.trans reference
  have base : f ≤ 1 + f := by linarith
  have one : 1 ≤ 1 + f := by linarith
  have positive : 0 < 1 + f := zero_lt_one.trans_le one
  calc
    _ ≤ (1 + f) ^ (K + 1) * (1 + f) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow fNonnegative base (by linarith only [powerLower])) positive.le
    _ = (1 + f) ^ (K + 2) := by
      rw [← Real.rpow_add_one positive.ne']
      congr 1
      ring
    _ ≤ (1 + f) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one buffer

/-- There is a polynomial side-width allowance between phase levels two
and three. Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialLevelTwo_buffered_upper_allowance
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u)
    {n : ℕ} (buffer : T.K + 2 ≤ (n : ℝ)) :
    T.lroot sign j 2 u + 1 / (P.rate j u * (1 + P.referenceLog j u) ^ n) < T.upr sign j u := by
  let f := P.referenceLog j u
  let L := P.rate j u
  let A := f ^ (T.K + 1)
  let a := T.lroot sign j 2 u
  let b := T.upr sign j u
  have regime := T.reg late
  have fLarge : 100 ≤ f := regime.f_ge j
  have Lpos : 0 < L := regime.rate_pos' j
  have Apos : 0 < A := T.fpow_pos late j
  have order : a < b := T.lroot_lt sign j (show (2 : Fin 4) < 3 by decide) late
  have speed := (th_diff_bounds regime T.hw sign (le_refl j) order.le
    (T.abs_lroot_le sign j 2 late) (T.abs_lroot_le sign j 3 late)).2
  have phaseB : th (D sign j) sign j u b = Real.arccos (T.level j 3 u) :=
    (T.lroot_spec sign j 3 late).2.2
  have phaseA : th (D sign j) sign j u a = Real.arccos (T.level j 2 u) :=
    (T.lroot_spec sign j 2 late).2.2
  rw [phaseB, phaseA] at speed
  have arc := arccos_sub_arccos (T.level_pos late j 3).le (T.level_bounds late j).2.1.le
    (by linarith [T.level_le late j 2])
  have levels : T.level j 2 u - T.level j 3 u = 1 / (64 * A) := by
    change 1 / (32 * A) - 1 / (64 * A) = _
    field_simp
    ring
  rw [levels] at arc
  have error := T.err_le late
  have errorPay := mul_le_mul_of_nonneg_right error
    (mul_nonneg Lpos.le (sub_nonneg.mpr order.le))
  have gap : 1 / (64 * A) ≤ (101 / 100) * L * (b - a) := by
    change Real.arccos (T.level j 3 u) - Real.arccos (T.level j 2 u) ≤
      (1 + H.error.value u) * L * (b - a) at speed
    nlinarith only [arc, speed, errorPay]
  have Fpow : A * (1 + f) ≤ (1 + f) ^ n :=
    initialRoom_rpow_mul_le_buffer (by linarith only [fLarge]) T.hK2 buffer
  have coeff : (64 : ℝ) * (101 / 100) < 1 + f := by linarith
  have den :
      (64 * A) * ((101 / 100) * L) < L * (1 + f) ^ n := by
    calc
      _ = ((64 * (101 / 100)) * A) * L := by ring
      _ < ((1 + f) * A) * L :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right coeff Apos) Lpos
      _ = (A * (1 + f)) * L := by ring
      _ ≤ (1 + f) ^ n * L := mul_le_mul_of_nonneg_right Fpow Lpos.le
      _ = _ := mul_comm _ _
  have gapDiv : 1 / (64 * A) / ((101 / 100) * L) ≤ b - a :=
    (div_le_iff₀ (mul_pos (by norm_num) Lpos)).mpr (by linarith only [gap])
  have height : 1 / (L * (1 + f) ^ n) < b - a := by
    calc
      _ < 1 / (64 * A) / ((101 / 100) * L) := by
        rw [div_div]
        exact one_div_lt_one_div_of_lt (by positivity) den
      _ ≤ _ := gapDiv
  change a + 1 / (L * (1 + f) ^ n) < b
  linarith only [height]

/-- The gap before phase level one contains the good collar and one
polynomial side-width allowance.
Source `02-flags.tex:581–630` and `04-calculus.tex:795–812`. -/
theorem initialLevelOne_buffered_inner_allowance
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u)
    {n : ℕ} (buffer : T.K + 2 ≤ (n : ℝ)) :
    T.good sign j u + T.cw j u + 1 / (P.rate j u * (1 + P.referenceLog j u) ^ n) <
      T.lroot sign j 1 u := by
  let f := P.referenceLog j u
  let L := P.rate j u
  let e := T.ε j
  let g := T.good sign j u
  let a := T.lroot sign j 1 u
  have regime := T.reg late
  have fLarge : 100 ≤ f := regime.f_ge j
  have Lpos : 0 < L := regime.rate_pos' j
  have ePos : 0 < e := T.ε_pos j
  have order : g < a := T.lroot_lt sign j (show (0 : Fin 4) < 1 by decide) late
  have speed := (th_diff_bounds regime T.hw sign (le_refl j) order.le
    (T.abs_lroot_le sign j 0 late) (T.abs_lroot_le sign j 1 late)).2
  have phaseA : th (D sign j) sign j u a = Real.arccos (T.level j 1 u) :=
    (T.lroot_spec sign j 1 late).2.2
  have phaseG : th (D sign j) sign j u g = Real.arccos (T.level j 0 u) :=
    (T.lroot_spec sign j 0 late).2.2
  rw [phaseA, phaseG] at speed
  have arc := arccos_sub_arccos (T.level_pos late j 1).le (T.level_bounds late j).2.2.2.1.le
    (by linarith [T.level_le late j 0])
  have levels : T.level j 0 u - T.level j 1 u = e / (2 * L) := by
    change e / L - e / (2 * L) = _
    field_simp
    ring
  rw [levels] at arc
  have error := T.err_le late
  have errorPay := mul_le_mul_of_nonneg_right error
    (mul_nonneg Lpos.le (sub_nonneg.mpr order.le))
  have gap : e / (2 * L) ≤ (101 / 100) * L * (a - g) := by
    change Real.arccos (T.level j 1 u) - Real.arccos (T.level j 0 u) ≤
      (1 + H.error.value u) * L * (a - g) at speed
    nlinarith only [arc, speed, errorPay]
  have powerOrder : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith only [T.hK2, buffer])
  have power : f ^ 2 ≤ (1 + f) ^ n :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ f) (by linarith : f ≤ 1 + f) 2).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + f) powerOrder)
  have rate : L ≤ e * f ^ 2 / 2000 := T.rate_le_sq late j
  have key : 5 * L ≤ e * (1 + f) ^ n := by
    have est := mul_le_mul_of_nonneg_left power ePos.le
    have product : 0 ≤ e * f ^ 2 := mul_nonneg ePos.le (sq_nonneg f)
    linarith only [rate, est, product]
  have allowance : 1 / (L * (1 + f) ^ n) ≤ e / (5 * L ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have key' := mul_le_mul_of_nonneg_right key Lpos.le
    nlinarith only [key']
  have gapDiv : e / (2 * L) / ((101 / 100) * L) ≤ a - g :=
    (div_le_iff₀ (mul_pos (by norm_num) Lpos)).mpr (by linarith only [gap])
  have collars :
      e / (4 * L ^ 2) + e / (5 * L ^ 2) < e / (2 * L) / ((101 / 100) * L) := by
    field_simp
    nlinarith only [ePos]
  change g + e / (4 * L ^ 2) + 1 / (L * (1 + f) ^ n) < a
  linarith only [allowance, gapDiv, collars]

#print axioms initialRoom_rpow_mul_le_buffer
#print axioms initialLevelTwo_buffered_upper_allowance
#print axioms initialLevelOne_buffered_inner_allowance

end Hilbert16.FramePolynomial.ChartRoomAssembly
