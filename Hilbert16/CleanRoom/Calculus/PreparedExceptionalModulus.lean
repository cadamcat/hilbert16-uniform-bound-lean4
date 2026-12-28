import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
/-! # The common exceptional-cost modulus -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- The exponentially small modulus measured by the smallest actual
real logarithm. Source: `02-flags.tex:289–296,793–835`. -/
def preparedExceptionalModulus : VanishingModulus where
  value := fun u => Real.exp (-(Real.exp u / 2))
  nonnegative := fun _ => (Real.exp_pos _).le
  tends_zero := by
    have grow := Real.tendsto_exp_atTop.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp grow
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using decay

/-- The exceptional allowance pays a fixed multiple of the next
logarithm, uniformly in the chosen native family and at any prescribed
finite power. Source: `02-flags.tex:793–835`. -/
theorem preparedExceptionalModulus_pays {C : ℝ} (Cnonnegative : 0 ≤ C) (power : ℕ) :
    ∃ floor : ℝ, 1 ≤ floor ∧ ∀ u f : ℝ, floor ≤ f → Real.exp u ≤ f →
      C * f ≤ preparedExceptionalModulus.value u * Real.exp f / (1 + f) ^ power := by
  let factor := C * 2 ^ power * 2 ^ (power + 1)
  have eventuallySmall := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (power + 1)).const_mul factor).comp
    (Filter.tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨floor₀, small⟩ := eventually_atTop.mp
    (eventuallySmall.eventually (Iio_mem_nhds (show (factor * 0 : ℝ) < 1 by norm_num)))
  refine ⟨max 1 floor₀, le_max_left _ _, ?_⟩
  intro u f large clock
  have one : 1 ≤ f := (le_max_left _ _).trans large
  have fPositive := zero_lt_one.trans_le one
  have decay := small f ((le_max_right _ _).trans large)
  change factor * (((1 / 2) * f) ^ (power + 1) * Real.exp (-((1 / 2) * f))) < 1 at decay
  have rewrite : 2 ^ (power + 1) * ((1 / 2) * f) ^ (power + 1) = f ^ (power + 1) := by
    rw [← mul_pow, show 2 * ((1 / 2) * f) = f by ring]
  have paid : C * 2 ^ power * f ^ (power + 1) * Real.exp (-(f / 2)) ≤ 1 := by
    rw [← rewrite, show -(f / 2) = -((1 / 2) * f) by ring]
    dsimp only [factor] at decay
    linarith only [decay]
  have polynomial : C * f * (1 + f) ^ power ≤ C * 2 ^ power * f ^ (power + 1) := by
    have compare := pow_le_pow_left₀ (show 0 ≤ 1 + f by positivity) (show 1 + f ≤ 2 * f by linarith only [one]) power
    calc
      _ ≤ C * f * (2 * f) ^ power := mul_le_mul_of_nonneg_left compare (mul_nonneg Cnonnegative fPositive.le)
      _ = _ := by rw [pow_succ, mul_pow]; ring
  have main := (mul_le_mul_of_nonneg_right polynomial (Real.exp_pos _).le).trans paid
  apply (le_div_iff₀ (pow_pos (by positivity) _)).mpr
  change C * f * (1 + f) ^ power ≤ Real.exp (-(Real.exp u / 2)) * Real.exp f
  calc
    _ ≤ Real.exp (f / 2) := by
      apply (mul_le_mul_iff_right₀ (Real.exp_pos (-(f / 2)))).mp
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith only [main]
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [clock])

/-- An uncapped offset plus an exponential in the next logarithm
has the prescribed logarithmic exceptional cost. The anchor stays
bounded below and the actual smallest logarithm supplies the clock.
Source: `02-flags.tex:793–835`. -/
theorem log_rate_le_exceptional_add_log {u anchor floor f rate x D K p : ℝ}
    (anchorFloor : -floor ≤ anchor) (floorNonnegative : 0 ≤ floor)
    (valueLarge : 1 ≤ f) (clock : Real.exp u ≤ f) (rateNonnegative : 0 ≤ rate)
    (xNonnegative : 0 ≤ x) (exceptional : Real.log (2 + x) ≤ D)
    (Knonnegative : 0 ≤ K) (powerNonnegative : 0 ≤ p)
    (bound : rate ≤ K * Real.exp (p * f) + x * Real.exp (u - anchor)) :
    Real.log (2 + rate) ≤ D + (1 + p + floor + Real.log (1 + K)) * f := by
  let A := (1 + p) * f + floor
  have fNonnegative := zero_le_one.trans valueLarge
  have time : u ≤ f := by linarith only [Real.add_one_le_exp u, clock]
  have pBudget : p * f ≤ A := by
    dsimp only [A]
    nlinarith only [fNonnegative, floorNonnegative]
  have anchorBudget : u - anchor ≤ A := by
    dsimp only [A]
    nlinarith only [time, anchorFloor, mul_nonneg powerNonnegative fNonnegative]
  have large : 0 ≤ A := by dsimp only [A]; positivity
  have size : 2 + rate ≤ (1 + K) * (2 + x) * Real.exp A := by
    have ratePaid : K * Real.exp (p * f) ≤ K * Real.exp A :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr pBudget) Knonnegative
    have offsetPaid : x * Real.exp (u - anchor) ≤ x * Real.exp A :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr anchorBudget) xNonnegative
    have constPaid : 2 ≤ 2 * Real.exp A := by linarith only [Real.one_le_exp large]
    have sum : 2 + K + x ≤ (1 + K) * (2 + x) := by
      nlinarith only [mul_nonneg Knonnegative xNonnegative, Knonnegative]
    have combined := mul_le_mul_of_nonneg_right sum (Real.exp_pos A).le
    linarith only [ratePaid, offsetPaid, constPaid, combined, bound]
  have logarithm := Real.log_le_log (show 0 < 2 + rate by positivity) size
  have Kpos : 0 < 1 + K := by positivity
  have xpos : 0 < 2 + x := by positivity
  rw [Real.log_mul (mul_ne_zero Kpos.ne' xpos.ne') (Real.exp_pos A).ne',
    Real.log_mul Kpos.ne' xpos.ne', Real.log_exp] at logarithm
  have coefficient : 0 ≤ floor + Real.log (1 + K) :=
    add_nonneg floorNonnegative (Real.log_nonneg (by linarith only [Knonnegative]))
  have growth := mul_le_mul_of_nonneg_left valueLarge coefficient
  dsimp only [A] at logarithm
  linarith only [exceptional, logarithm, growth]

/-- At a genuinely large exceptional mark, the explicit positive
uncapped term pays the lower speed. Source: `02-flags.tex:793–835`. -/
theorem exceptional_offset_speed_lower {u anchor x rate C : ℝ} (xNonnegative : 0 ≤ x) (CLarge : 2 ≤ C)
    (large : C < Real.log (2 + x)) (speed : x * Real.exp (u - anchor) ≤ rate) :
    Real.exp (Real.log (2 + x)) * Real.exp (u - anchor) / C ≤ rate := by
  have CPositive := (by norm_num : (0 : ℝ) < 2).trans_le CLarge
  have xPositive : 0 < 2 + x := by positivity
  have xLarge : 2 ≤ x := by
    have logFour : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have comp : Real.log 4 ≤ Real.log (2 + x) := logFour.trans (CLarge.trans large.le)
    have rise := Real.exp_le_exp.mpr comp
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log xPositive] at rise
    linarith only [rise]
  rw [Real.exp_log xPositive, show (2 + x) * Real.exp (u - anchor) / C =
    ((2 + x) / C) * Real.exp (u - anchor) by ring]
  have pay : (2 + x) / C ≤ x := (div_le_iff₀ CPositive).mpr (by
    nlinarith only [xLarge, mul_le_mul_of_nonneg_right CLarge xNonnegative])
  exact (mul_le_mul_of_nonneg_right pay (Real.exp_pos _).le).trans speed

#print axioms preparedExceptionalModulus
#print axioms preparedExceptionalModulus_pays
#print axioms log_rate_le_exceptional_add_log
#print axioms exceptional_offset_speed_lower

end Hilbert16.CleanRoom
