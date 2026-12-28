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
/-! # A polynomial margin on the eventual angular range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

private theorem initialMargin_re_ge_above_floor_of_nonneg
    {ρ t K : ℝ} (KLower : 2 ≤ K) (KUpper : K ≤ 4) (large : 99 ≤ ρ) (nonnegative : 0 ≤ t) (phase : t ≤ Real.pi / 2) :
    (2 / 5 : ℝ) * Real.exp ρ / ρ ^ (K + 1) ≤
      (Complex.exp ((ρ : ℂ) + (t : ℂ) * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + (t : ℂ) * Complex.I))).re := by
  let L : ℂ := (ρ : ℂ) + (t : ℂ) * Complex.I
  have ρPositive : 0 < ρ := by linarith only [large]
  have Lre : L.re = ρ := by simp [L]
  have Lim : L.im = t := by simp [L]
  have Lne : L ≠ 0 := by
    intro eq
    have h := congrArg Complex.re eq
    rw [Lre, Complex.zero_re] at h
    linarith only [h, ρPositive]
  have cosine := Hilbert16.FlagContours.margin_cos_lower (ρ := ρ) (t := t) (K := K)
    (by linarith only [large]) nonnegative phase (by linarith only [KLower]) KUpper KLower
  have normBound : ‖L‖ ≤ (51 / 50) * ρ := by
    have h := (Hilbert16.FlagContours.norm_le_of_small_im (t := t) ρPositive).2
    rw [abs_of_nonneg nonnegative] at h
    change ‖L‖ ≤ ρ + t at h
    linarith only [h, phase, Real.pi_lt_d2, large]
  have powerBound : ‖L‖ ^ K ≤ (5 / 4) * ρ ^ K := by
    calc
      _ ≤ ((51 / 50 : ℝ) * ρ) ^ K :=
        Real.rpow_le_rpow (norm_nonneg _) normBound (by linarith only [KLower])
      _ = (51 / 50 : ℝ) ^ K * ρ ^ K := Real.mul_rpow (by norm_num) ρPositive.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ρPositive.le _)
        calc
          _ ≤ (51 / 50 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) KUpper
          _ ≤ _ := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
  have inverse : (4 / 5 : ℝ) / ρ ^ K ≤ ‖L‖ ^ (-K) := by
    rw [Real.rpow_neg (norm_nonneg _), ← one_div]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ρPositive _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr Lne) _)]
    linarith only [powerBound]
  change _ ≤ (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re
  rw [Hilbert16.FlagContours.re_exp_div_cpowK L K Lne, Lre, Lim]
  calc
    _ = Real.exp ρ * ((4 / 5 : ℝ) / ρ ^ K) * (1 / (2 * ρ)) := by
      rw [Real.rpow_add_one ρPositive.ne']
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left inverse (Real.exp_pos _).le) cosine
      (by positivity) (by positivity)

private theorem initialMargin_re_ge_above_floor
    {L : ℂ} {K : ℝ} (KLower : 2 ≤ K) (KUpper : K ≤ 4) (large : 99 ≤ L.re) (phase : |L.im| ≤ Real.pi / 2) :
    (2 / 5 : ℝ) * Real.exp L.re / L.re ^ (K + 1) ≤
      (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  have coordinates : L = (L.re : ℂ) + (L.im : ℂ) * Complex.I := (Complex.re_add_im L).symm
  rcases le_or_gt 0 L.im with nonnegative | negative
  · have h := initialMargin_re_ge_above_floor_of_nonneg KLower KUpper large nonnegative
      (by simpa only [abs_of_nonneg nonnegative] using phase)
    rwa [← coordinates] at h
  · have h := initialMargin_re_ge_above_floor_of_nonneg KLower KUpper large (t := -L.im) (by linarith only [negative])
      (by simpa only [abs_of_neg negative] using phase)
    have negativeCoordinates : (L.re : ℂ) + ((-(-L.im) : ℝ) : ℂ) * Complex.I = L := by
      simpa only [neg_neg] using coordinates.symm
    have mirror := Hilbert16.FlagContours.margin_re_neg (ρ := L.re) (t := -L.im) (K := K)
      (by linarith only [large])
    rw [negativeCoordinates] at mirror
    exact h.trans_eq mirror.symm

/-- The polynomial margin pays a third of the reference exponential
divided by the logarithm raised to one more than the side power. This leaves
slack for the side correction and the room beyond it.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_margin_ge_above_floor
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u v : ℝ} (late : T.S0 < u)
    (height : |v| ≤ 2 / P.rate j u) (phase : |th (D sign j) sign j u v| ≤ Real.pi / 2) :
    Real.exp (P.referenceLog j u) / (3 * (P.referenceLog j u) ^ (T.K + 1)) ≤
      (margin (D sign j) j T.K (atHeight sign u v)).re := by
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
  have pointwise := initialMargin_re_ge_above_floor T.hK2 T.hK4 ρLarge imBound
  have expLower : Real.exp f * (49 / 50) ≤ Real.exp ρ := by
    calc
      _ ≤ Real.exp f * Real.exp (-H.error.value u) :=
        mul_le_mul_of_nonneg_left (exp_neg_err_ge regime) (Real.exp_pos _).le
      _ = Real.exp (f - H.error.value u) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr lower
  have powUpper : ρ ^ (T.K + 1) ≤ (11 / 10) * f ^ (T.K + 1) := by
    have h : ρ ≤ (101 / 100) * f := by linarith only [fLarge, upper, error]
    calc
      _ ≤ ((101 / 100 : ℝ) * f) ^ (T.K + 1) :=
        Real.rpow_le_rpow ρPositive.le h (by linarith only [T.hK2])
      _ = (101 / 100 : ℝ) ^ (T.K + 1) * f ^ (T.K + 1) :=
        Real.mul_rpow (by norm_num) fPositive.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg fPositive.le _)
        calc
          _ ≤ (101 / 100 : ℝ) ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [T.hK4])
          _ ≤ _ := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
  have bound : Real.exp f / (3 * f ^ (T.K + 1)) ≤ (2 / 5 : ℝ) * Real.exp ρ / ρ ^ (T.K + 1) := by
    have fPower := Real.rpow_pos_of_pos fPositive (T.K + 1)
    rw [div_le_div_iff₀ (mul_pos (by norm_num) fPower) (Real.rpow_pos_of_pos ρPositive _)]
    have expStep := mul_le_mul_of_nonneg_right expLower fPower.le
    have powStep := mul_le_mul_of_nonneg_left powUpper (Real.exp_pos f).le
    nlinarith only [expStep, powStep, show 0 ≤ Real.exp f * f ^ (T.K + 1) by positivity]
  exact bound.trans pointwise

#print axioms initialSetup_margin_ge_above_floor

end Hilbert16.FramePolynomial.ChartRoomAssembly
