import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-! # The sixth-power allowance on the inward side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The gap before phase level one contains the good collar and one
sixth-power side-width allowance.
Source `02-flags.tex:581–630` and `04-calculus.tex:795–812`. -/
theorem initialLevelOne_sixth_power_inner_allowance
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u) :
    T.good sign j u + T.cw j u + 1 / (P.rate j u * (1 + P.referenceLog j u) ^ 6) <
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
  have fOne : 0 < 1 + f := by linarith
  have power : f ^ 2 ≤ (1 + f) ^ 6 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ f) (by linarith : f ≤ 1 + f) 2).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + f) (by norm_num : (2 : ℕ) ≤ 6))
  have rate : L ≤ e * f ^ 2 / 2000 := T.rate_le_sq late j
  have key : 5 * L ≤ e * (1 + f) ^ 6 := by
    have est := mul_le_mul_of_nonneg_left power ePos.le
    have product : 0 ≤ e * f ^ 2 := mul_nonneg ePos.le (sq_nonneg f)
    linarith only [rate, est, product]
  have allowance : 1 / (L * (1 + f) ^ 6) ≤ e / (5 * L ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have key' := mul_le_mul_of_nonneg_right key Lpos.le
    nlinarith only [key']
  have gapDiv : e / (2 * L) / ((101 / 100) * L) ≤ a - g :=
    (div_le_iff₀ (mul_pos (by norm_num) Lpos)).mpr (by linarith only [gap])
  have collars :
      e / (4 * L ^ 2) + e / (5 * L ^ 2) < e / (2 * L) / ((101 / 100) * L) := by
    field_simp
    nlinarith only [ePos]
  change g + e / (4 * L ^ 2) + 1 / (L * (1 + f) ^ 6) < a
  linarith only [allowance, gapDiv, collars]

/-- The good collar is separated from the side by more than the inverse
sixth-power height allowance. Source `02-flags.tex:581–619,659–697`. -/
theorem initialSide_sixth_power_inner_allowance
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u) :
    T.good sign j u + T.cw j u + 1 / (P.rate j u * (1 + P.referenceLog j u) ^ 6) <
      T.side sign j u := by
  exact (initialLevelOne_sixth_power_inner_allowance T sign j late).trans (T.side_spec sign j late).1

#print axioms initialLevelOne_sixth_power_inner_allowance
#print axioms initialSide_sixth_power_inner_allowance

end Hilbert16.FramePolynomial.ChartRoomAssembly
