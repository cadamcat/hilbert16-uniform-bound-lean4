import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
/-! # A common decay bound for angular Taylor remainders -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

/-- Since the smallest logarithm on the real ray is `exp u`, every
reciprocal logarithmic scale times a fixed polylogarithm has a common
exponentially vanishing bound. Source: `02-flags.tex:289–296,369–385,532–552`. -/
theorem polylog_over_scale_le_of_clock (power : ℕ) :
    ∃ start : ℝ, ∀ u f : ℝ, start ≤ u → Real.exp u ≤ f →
      (1 + Real.log f) ^ power ≤ Real.exp (-u / 2) * f := by
  obtain ⟨threshold, small⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero power).eventually
      (Iio_mem_nhds (show 0 < 1 / (4 : ℝ) ^ power by positivity)))
  let start := 2 * max 1 threshold
  refine ⟨start, fun u f late reference => ?_⟩
  have fPos := (Real.exp_pos u).trans_le reference
  have uLog : u ≤ Real.log f := by
    refine Real.exp_le_exp.mp ?_
    rwa [Real.exp_log fPos]
  let a := Real.log f / 2
  have aOne : 1 ≤ a := by
    have := le_max_left (1 : ℝ) threshold
    dsimp only [start] at late
    dsimp only [a]
    linarith only [this, late, uLog]
  have aLarge : threshold ≤ a := by
    have := le_max_right (1 : ℝ) threshold
    dsimp only [start] at late
    dsimp only [a]
    linarith only [this, late, uLog]
  have smallA := small a aLarge
  change a ^ power * Real.exp (-a) < 1 / (4 : ℝ) ^ power at smallA
  have factor : 0 < (4 : ℝ) ^ power := by positivity
  have product := (lt_div_iff₀ factor).mp smallA
  have budget : (4 * a) ^ power ≤ Real.exp a := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (-a))).mp
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_pow]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using product.le
  have logNonneg : 0 ≤ 1 + Real.log f := by dsimp only [a] at aOne; linarith only [aOne]
  have logBound : 1 + Real.log f ≤ 4 * a := by dsimp only [a] at *; linarith only [aOne]
  have size := (pow_le_pow_left₀ logNonneg logBound power).trans budget
  have rewritten : Real.exp a = Real.exp (-a) * f := by
    rw [← Real.exp_log fPos, ← Real.exp_add]
    congr 1
    dsimp only [a]
    ring
  exact size.trans (rewritten.trans_le (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by dsimp only [a]; linarith only [uLog])) fPos.le))

/-- The angular width and the real lower speed bounds convert all
required second-derivative remainders into one common scalar error.
The gap is estimated directly using its own speed. Source:
`02-flags.tex:389–404,532–552`. -/
theorem angularRemainder_of_polylog {f gap speed gapSpeed bandSpeed K width error : ℝ}
    (power : ℕ) (fLarge : 1 ≤ f) (gapLarge : 1 ≤ gap) (gapLe : gap ≤ f)
    (rate : f / 2 ≤ speed) (gapRate : gap / 2 ≤ gapSpeed) (bandRate : f / 2 ≤ bandSpeed)
    (Knonneg : 0 ≤ K) (widthNonneg : 0 ≤ width) (errorNonneg : 0 ≤ error) {v : ℝ}
    (angularWidth : |v| ≤ width / bandSpeed)
    (polylog : (1 + Real.log f) ^ power ≤ error * f) :
    K * f * (1 + Real.log f) ^ power * |v| ^ 2 ≤ 4 * K * width ^ 2 * error ∧
    K * f * (1 + Real.log f) ^ power * |v| ≤ 4 * K * width * error * speed ∧
    K * gap * (1 + Real.log gap) ^ power * |v| ≤ 4 * K * width * error * gapSpeed ∧
    K * f * (1 + Real.log f) ^ power ≤ 4 * K * error * speed ^ 2 := by
  let L := (1 + Real.log f) ^ power
  let G := (1 + Real.log gap) ^ power
  have fNonneg := zero_le_one.trans fLarge
  have gapNonneg := zero_le_one.trans gapLarge
  have speedNonneg : 0 ≤ speed := by linarith only [fLarge, rate]
  have Lnonneg : 0 ≤ L := pow_nonneg (by linarith only [Real.log_nonneg fLarge]) _
  have Gnonneg : 0 ≤ G := pow_nonneg (by linarith only [Real.log_nonneg gapLarge]) _
  have GleL : G ≤ L := by
    apply pow_le_pow_left₀ (by linarith only [Real.log_nonneg gapLarge])
    exact add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le gapLarge) gapLe)
  have widthPaid : f * |v| ≤ 2 * width := by
    have bandPos : 0 < bandSpeed := by linarith only [fLarge, bandRate]
    have height := (le_div_iff₀ bandPos).mp angularWidth
    have bound := mul_le_mul_of_nonneg_right bandRate (abs_nonneg v)
    linarith only [height, bound]
  have variation : L * |v| ≤ 2 * width * error := calc
    _ ≤ (error * f) * |v| := mul_le_mul_of_nonneg_right polylog (abs_nonneg v)
    _ = error * (f * |v|) := mul_assoc _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left widthPaid errorNonneg).trans_eq (mul_comm _ _)
  have variationGap : G * |v| ≤ 2 * width * error :=
    (mul_le_mul_of_nonneg_right GleL (abs_nonneg v)).trans variation
  have pair := mul_le_mul widthPaid variation (mul_nonneg Lnonneg (abs_nonneg v))
    (mul_nonneg (by norm_num) widthNonneg)
  have rateExpense := mul_le_mul_of_nonneg_right rate (show 0 ≤ 4 * K * width * error by positivity)
  have gapExpense := mul_le_mul_of_nonneg_right gapRate (show 0 ≤ 4 * K * width * error by positivity)
  have rateSquare : f ^ 2 ≤ 4 * speed ^ 2 := by
    have twice : f ≤ 2 * speed := by linarith only [rate]
    have square := pow_le_pow_left₀ fNonneg twice 2
    nlinarith only [square]
  constructor
  · have paid := mul_le_mul_of_nonneg_left pair Knonneg
    change K * f * L * |v| ^ 2 ≤ _
    linarith only [paid]
  constructor
  · have paid := mul_le_mul_of_nonneg_left variation (mul_nonneg Knonneg fNonneg)
    change K * f * L * |v| ≤ _
    linarith only [paid, rateExpense]
  constructor
  · have paid := mul_le_mul_of_nonneg_left variationGap (mul_nonneg Knonneg gapNonneg)
    change K * gap * G * |v| ≤ _
    linarith only [paid, gapExpense]
  · have paid := mul_le_mul_of_nonneg_left polylog (mul_nonneg Knonneg fNonneg)
    have square := mul_le_mul_of_nonneg_left rateSquare (mul_nonneg Knonneg errorNonneg)
    linarith only [paid, square]

#print axioms polylog_over_scale_le_of_clock
#print axioms angularRemainder_of_polylog

end Hilbert16.CleanRoom
