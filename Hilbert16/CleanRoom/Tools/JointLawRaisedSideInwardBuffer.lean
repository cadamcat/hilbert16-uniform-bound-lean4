import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # The polynomial margin inside a raised side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- In the original positive-height angular slice the owning phase
remains in its original positive-cosine interval. The root strip of
width `1 / rate` gives the same absolute phase bound below the ray.
Source: 02-flags.tex:352–364,581–630. -/
theorem inwardSide_abs_phase (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u t : ℝ}
    (inside : atHeight sign u t ∈ (G.room sign j).domain) (error : G.error.value u ≤ 1 / 100)
    (lower : -(1 / P.rate j u) ≤ t) :
    |((G.determination sign j).logarithm j (atHeight sign u t)).im| ≤ Real.pi / 2 := by
  let z := atHeight sign u t
  let L := G.determination sign j
  have hz : z.re = u := atHeight_re sign u t
  have past : (G.room sign j).start < u := hz ▸ inside.1
  have rate := G.rates_positive sign j u past
  change |(L.logarithm j z).im| ≤ Real.pi / 2
  by_cases positive : 0 ≤ t
  · have low := Hilbert16.Separation.signedPhase_nonnegative G inside le_rfl positive (by linarith)
    have high := Hilbert16.Separation.signedPhase_lt_pi_div_two G inside le_rfl (by linarith)
    rw [← show |Hilbert16.Separation.signedPhase G sign j j u t| = |(L.logarithm j z).im| from by
      simp only [Hilbert16.Separation.signedPhase, abs_mul, abs_lateralSign, one_mul, L, z], abs_of_nonneg low]
    exact high.le
  · have tBound : |t| * P.rate j u ≤ 1 := by
      apply (le_div_iff₀ rate).mp
      rw [abs_of_neg (lt_of_not_ge positive)]
      linarith
    have approx := G.angular_imaginary sign j j z le_rfl inside
    rw [hz, abs_atHeight_im] at approx
    have zBound : |z.im * P.rate j u| ≤ 1 := by
      rw [abs_mul, abs_atHeight_im, abs_of_pos rate]
      exact tBound
    calc
      _ = |(L.logarithm j z).im - z.im * P.rate j u + z.im * P.rate j u| := by rw [sub_add_cancel]
      _ ≤ |(L.logarithm j z).im - z.im * P.rate j u| + |z.im * P.rate j u| := abs_add_le _ _
      _ ≤ (1 / 100 : ℝ) + 1 := by
        apply add_le_add _ zBound
        exact approx.trans (by
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left tBound (G.error.nonnegative u)).trans_eq (mul_one _) |>.trans error)
      _ ≤ _ := by linarith [Real.pi_gt_three]

/-- The real polynomial correction on the old room controls the
chosen power's side buffer.
Source: 02-flags.tex:602–630,659–697; 03-separation.tex:43–54. -/
theorem sideCorrection_pays_buffer (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} {power c : ℝ} (powerLower : 2 ≤ power) (powerUpper : power ≤ 4)
    (inside : z ∈ (G.room sign j).domain) (large : 11 ≤ P.referenceLog j z.re)
    (error : G.error.value z.re ≤ 1 / 100) (phase : |((G.determination sign j).logarithm j z).im| ≤ Real.pi / 2)
    (constant : 256 ≤ c) :
    P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (power + 1)) ≤
      (margin (G.determination sign j) j power z).re := by
  let L := (G.determination sign j).logarithm j z
  let f := P.referenceLog j z.re
  have close := G.angular_real sign j j z le_rfl inside
  have low : 10 ≤ L.re := by linarith [(abs_le.mp close).1]
  have high : L.re ≤ 2 * f := by linarith [(abs_le.mp close).2]
  have fPositive : 0 < f := by linarith
  let K := power + 1
  have kPositive : 0 ≤ K := by dsimp [K]; linarith [powerLower]
  have expHalf : Real.exp f / 2 ≤ Real.exp L.re := by
    calc
      _ = Real.exp f * (1 / 2) := by ring
      _ ≤ Real.exp f * Real.exp (-(1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp close).1]
  have factor : L.re ^ K ≤ 32 * f ^ K := by
    calc
      _ ≤ (2 * f) ^ K := Real.rpow_le_rpow (by linarith) high kPositive
      _ = 2 ^ K * f ^ K := Real.mul_rpow (by norm_num) fPositive.le
      _ ≤ (2 : ℝ) ^ (5 : ℝ) * f ^ K := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [K]; linarith [powerUpper]))
        (Real.rpow_nonneg fPositive.le _)
      _ = _ := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have denom : 8 * L.re ^ K ≤ c * f ^ K := by
    calc
      _ ≤ 256 * f ^ K := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right constant (Real.rpow_nonneg fPositive.le _)
  have marginLower := margin_re_lower (L := L) low phase powerLower powerUpper
  change Real.exp f / (c * f ^ K) ≤ (Complex.exp L / Complex.exp ((power : ℂ) * Complex.log L)).re
  calc
    _ ≤ Real.exp f / (8 * L.re ^ K) := by
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)) denom
    _ = (Real.exp f / 2) / (4 * L.re ^ K) := by ring
    _ ≤ Real.exp L.re / (4 * L.re ^ K) := div_le_div_of_nonneg_right expHalf (by positivity)
    _ ≤ _ := marginLower

/-- At an inward point with a nonnegative raised barrier, the real
polynomial margin pays the requested side buffer on the original
determination. Source: 02-flags.tex:602–630,659–697. -/
theorem raisedSide_buffer_of_nonnegative_barrier (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} {w c : ℝ} (inside : z ∈ (G.room sign j).domain) (large : 11 ≤ P.referenceLog j z.re)
    (error : G.error.value z.re ≤ 1 / 100) (phase : |((G.determination sign j).logarithm j z).im| ≤ Real.pi / 2)
    (constant : 256 ≤ c) (nonnegative : 0 ≤ ((G.determination sign j).barrier j w G.sidePower z).re) :
    w * (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re) +
      P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by
  have marginBound := sideCorrection_pays_buffer G G.sidePower_lower G.sidePower_upper
    inside large error phase constant
  rw [barrier_re] at nonnegative
  unfold margin at marginBound
  linarith only [nonnegative, marginBound]

#print axioms inwardSide_abs_phase
#print axioms sideCorrection_pays_buffer
#print axioms raisedSide_buffer_of_nonnegative_barrier

end Hilbert16.CleanRoom.JointGrowth
