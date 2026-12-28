import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-! # A sixth-power height allowance past the side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- There is a sixth-power side-width allowance between phase levels two
and three. Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialLevelTwo_sixth_power_upper_allowance
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u) :
    T.lroot sign j 2 u + 1 / (P.rate j u * (1 + P.referenceLog j u) ^ 6) < T.upr sign j u := by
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
  have Fpow : A ≤ (1 + f) ^ 5 := by
    have low : 1 ≤ f := by linarith
    have step : A ≤ f ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le low (by linarith [T.hK4])
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at step
    exact step.trans (pow_le_pow_left₀ (by linarith) (by linarith) 5)
  have fOne : 0 < 1 + f := by linarith
  have coeff : (64 : ℝ) * (101 / 100) < 1 + f := by linarith
  have den :
      (64 * A) * ((101 / 100) * L) < L * (1 + f) ^ 6 := by
    calc
      _ ≤ ((64 * (101 / 100)) * L) * (1 + f) ^ 5 := by
        calc
          _ = ((64 * (101 / 100)) * L) * A := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left Fpow (by positivity)
      _ < ((1 + f) * L) * (1 + f) ^ 5 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right coeff Lpos) (pow_pos fOne _)
      _ = _ := by ring
  have gapDiv : 1 / (64 * A) / ((101 / 100) * L) ≤ b - a :=
    (div_le_iff₀ (mul_pos (by norm_num) Lpos)).mpr (by linarith only [gap])
  have height : 1 / (L * (1 + f) ^ 6) < b - a := by
    calc
      _ < 1 / (64 * A) / ((101 / 100) * L) := by
        rw [div_div]
        exact one_div_lt_one_div_of_lt (by positivity) den
      _ ≤ _ := gapDiv
  change a + 1 / (L * (1 + f) ^ 6) < b
  linarith only [height]

/-- The gap from the side to the outer phase level contains a height of
one reciprocal rate times the inverse sixth power of the logarithm.
This is enough for twice the maximum sixth-power side width when the
room constant is at least four. Source `02-flags.tex:602–619,659–697`. -/
theorem initialSide_sixth_power_upper_allowance
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u) :
    T.side sign j u + 1 / (P.rate j u * (1 + P.referenceLog j u) ^ 6) < T.upr sign j u := by
  exact (add_lt_add_of_lt_of_le (T.side_spec sign j late).2.1 le_rfl).trans
    (initialLevelTwo_sixth_power_upper_allowance T sign j late)

#print axioms initialLevelTwo_sixth_power_upper_allowance
#print axioms initialSide_sixth_power_upper_allowance

end Hilbert16.FramePolynomial.ChartRoomAssembly
