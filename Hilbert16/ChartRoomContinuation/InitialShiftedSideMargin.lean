import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Trig
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Side
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # A fourth-power margin on the eventual angular range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

private theorem initialMargin_four_re_ge_of_nonneg
    {ρ t : ℝ} (large : 99 ≤ ρ) (nonnegative : 0 ≤ t) (phase : t ≤ Real.pi / 2) :
    (2 / 5 : ℝ) * Real.exp ρ / ρ ^ 5 ≤
      (Complex.exp ((ρ : ℂ) + (t : ℂ) * Complex.I) /
        Complex.exp ((4 : ℂ) * Complex.log ((ρ : ℂ) + (t : ℂ) * Complex.I))).re := by
  let L : ℂ := (ρ : ℂ) + (t : ℂ) * Complex.I
  have ρPositive : 0 < ρ := by linarith only [large]
  have Lre : L.re = ρ := by simp [L]
  have Lim : L.im = t := by simp [L]
  have Lne : L ≠ 0 := by
    intro eq
    have h := congrArg Complex.re eq
    rw [Lre, Complex.zero_re] at h
    linarith only [h, ρPositive]
  have cosine := Hilbert16.FlagContours.margin_cos_lower (ρ := ρ) (t := t) (K := 4)
    (by linarith only [large]) nonnegative phase (by norm_num) le_rfl (by norm_num)
  have normBound : ‖L‖ ≤ (51 / 50) * ρ := by
    have h := (Hilbert16.FlagContours.norm_le_of_small_im (t := t) ρPositive).2
    rw [abs_of_nonneg nonnegative] at h
    change ‖L‖ ≤ ρ + t at h
    linarith only [h, phase, Real.pi_lt_d2, large]
  have powerBound : ‖L‖ ^ 4 ≤ (5 / 4) * ρ ^ 4 := by
    calc
      _ ≤ ((51 / 50 : ℝ) * ρ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) normBound _
      _ = (51 / 50 : ℝ) ^ 4 * ρ ^ 4 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ρPositive.le _)
  have inverse : (4 / 5 : ℝ) / ρ ^ 4 ≤ ‖L‖ ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div]
    rw [div_le_div_iff₀ (pow_pos ρPositive _) (pow_pos (norm_pos_iff.mpr Lne) _)]
    linarith only [powerBound]
  change _ ≤ (Complex.exp L / Complex.exp ((4 : ℝ) * Complex.log L)).re
  rw [Hilbert16.FlagContours.re_exp_div_cpowK L 4 Lne, Lre, Lim]
  calc
    _ = Real.exp ρ * ((4 / 5 : ℝ) / ρ ^ 4) * (1 / (2 * ρ)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left inverse (Real.exp_pos _).le) cosine
      (by positivity) (by positivity)

private theorem initialMargin_four_re_ge
    {L : ℂ} (large : 99 ≤ L.re) (phase : |L.im| ≤ Real.pi / 2) :
    (2 / 5 : ℝ) * Real.exp L.re / L.re ^ 5 ≤
      (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re := by
  have coordinates : L = (L.re : ℂ) + (L.im : ℂ) * Complex.I := (Complex.re_add_im L).symm
  rcases le_or_gt 0 L.im with nonnegative | negative
  · have h := initialMargin_four_re_ge_of_nonneg large nonnegative
      (by simpa only [abs_of_nonneg nonnegative] using phase)
    rwa [← coordinates] at h
  · have h := initialMargin_four_re_ge_of_nonneg large (t := -L.im) (by linarith only [negative])
      (by simpa only [abs_of_neg negative] using phase)
    have negativeCoordinates : (L.re : ℂ) + ((-(-L.im) : ℝ) : ℂ) * Complex.I = L := by
      simpa only [neg_neg] using coordinates.symm
    have mirror := Hilbert16.FlagContours.margin_re_neg (ρ := L.re) (t := -L.im) (K := 4)
      (by linarith only [large])
    rw [negativeCoordinates, Complex.ofReal_ofNat] at mirror
    exact h.trans_eq mirror.symm

/-- The fourth-power margin pays a third of the reference exponential
divided by the fifth power of its logarithm. This leaves slack for a small
side correction and the sixth-power fringe.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_margin_four_ge
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u v : ℝ} (late : T.S0 < u)
    (height : |v| ≤ 2 / P.rate j u) (phase : |th (D sign j) sign j u v| ≤ Real.pi / 2) :
    Real.exp (P.referenceLog j u) / (3 * (P.referenceLog j u) ^ 5) ≤
      (margin (D sign j) j 4 (atHeight sign u v)).re := by
  let f := P.referenceLog j u
  let L := (D sign j).logarithm j (atHeight sign u v)
  let ρ := L.re
  have regime := T.reg late
  have fLarge : 100 ≤ f := regime.f_ge j
  have fPositive : 0 < f := by linarith only [fLarge]
  have error := regime.err
  obtain ⟨lower, upper⟩ := rl_bounds regime T.hw sign le_rfl height
  change f - H.error.value u ≤ ρ at lower
  change ρ ≤ f + H.error.value u at upper
  have ρLarge : 99 ≤ ρ := by linarith only [fLarge, lower, error]
  have ρPositive : 0 < ρ := by linarith only [ρLarge]
  have imBound : |L.im| ≤ Real.pi / 2 := by
    simpa only [L, abs_lg_im] using phase
  have pointwise := initialMargin_four_re_ge ρLarge imBound
  have expLower : Real.exp f * (49 / 50) ≤ Real.exp ρ := by
    calc
      _ ≤ Real.exp f * Real.exp (-H.error.value u) :=
        mul_le_mul_of_nonneg_left (exp_neg_err_ge regime) (Real.exp_pos _).le
      _ = Real.exp (f - H.error.value u) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr lower
  have powUpper : ρ ^ 5 ≤ (11 / 10) * f ^ 5 := by
    have h : ρ ≤ (101 / 100) * f := by linarith only [fLarge, upper, error]
    calc
      _ ≤ ((101 / 100 : ℝ) * f) ^ 5 := pow_le_pow_left₀ ρPositive.le h _
      _ = (101 / 100 : ℝ) ^ 5 * f ^ 5 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg fPositive.le _)
  have bound : Real.exp f / (3 * f ^ 5) ≤ (2 / 5 : ℝ) * Real.exp ρ / ρ ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos ρPositive _)]
    have expStep := mul_le_mul_of_nonneg_right expLower (pow_nonneg fPositive.le 5)
    have powStep := mul_le_mul_of_nonneg_left powUpper (Real.exp_pos f).le
    nlinarith only [expStep, powStep, show 0 ≤ Real.exp f * f ^ 5 by positivity]
  exact bound.trans pointwise

#print axioms initialSetup_margin_four_ge

end Hilbert16.FramePolynomial.ChartRoomAssembly
