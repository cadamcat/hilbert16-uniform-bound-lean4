import Hilbert16.CleanRoom.Calculus.PreparedEntireCapCorrection
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapRegimes
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskVariation
/-! # The finite jet of a small cap increment on the child's disk -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set
open scoped Topology

/-- An exponential loss at the terminal logarithm pays every fixed
power of its logarithm on one numerical tail.
Source: `02-flags.tex:426–447,519–532`. -/
theorem preparedCap_polylog_mul_exp_le_one {C a : ℝ} (Cnonnegative : 0 ≤ C) (aPositive : 0 < a)
    (power : ℕ) :
    ∃ floor : ℝ, ∀ f : ℝ, floor ≤ f → C * (1 + Real.log f) ^ power * Real.exp (-(a * f)) ≤ 1 := by
  let factor := C * a⁻¹ ^ power
  have limit := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero power).const_mul factor).comp
    (Filter.tendsto_id.const_mul_atTop aPositive)
  obtain ⟨floor₀, small⟩ := eventually_atTop.mp
    (limit.eventually (Iio_mem_nhds (show (factor * 0 : ℝ) < 1 by norm_num)))
  refine ⟨max 1 floor₀, fun f large => ?_⟩
  have one : 1 ≤ f := (le_max_left _ _).trans large
  have logLe : 1 + Real.log f ≤ f := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le one)]
  have poly := pow_le_pow_left₀ (by linarith only [Real.log_nonneg one]) logLe power
  have paid := small f ((le_max_right _ _).trans large)
  change factor * ((a * f) ^ power * Real.exp (-(a * f))) < 1 at paid
  have normalize : a⁻¹ ^ power * (a * f) ^ power = f ^ power := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ aPositive.ne', one_mul]
  calc
    _ ≤ C * f ^ power * Real.exp (-(a * f)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly Cnonnegative) (Real.exp_pos _).le
    _ = factor * ((a * f) ^ power * Real.exp (-(a * f))) := by
      dsimp only [factor]
      rw [← normalize]
      ring
    _ ≤ _ := paid.le

/-- Shrink the terminal disk by one logarithmic power. The terminal
logarithm's relative displacement and the absolute displacement of
the uncapped exponential then preserve the small cap ratio.
Source: `02-flags.tex:305–322,426–447,519–532`. -/
theorem preparedCapCorrection_control_on_disk {L : ℂ → ℂ} {center : ℂ} {f x y C : ℝ}
    (fLarge : 2 ≤ f) (Cnonnegative : 0 ≤ C) (cutoff : 16 * (1 + C) ≤ 1 + Real.log f)
    (xNonnegative : 0 ≤ x) (smallX : x ≤ Real.exp (f / 2)) (largeY : Real.exp (3 * f / 4) ≤ y)
    (power : ℕ)
    (analytic : AnalyticOnNhd ℂ L (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖L w‖ ≤ C * f) :
    let r := 1 / (1 + Real.log f) ^ (power + 1)
    let X := fun w => (x : ℂ) * Complex.exp (w - center)
    let Y := fun w => (y : ℂ) * Complex.exp (L w - L center)
    AnalyticOnNhd ℂ X (closedBall center r) ∧ AnalyticOnNhd ℂ Y (closedBall center r) ∧
    (∀ w ∈ closedBall center r, Y w ≠ 0) ∧
    (∀ w ∈ closedBall center r, ‖X w‖ ≤ Real.exp 1 * x) ∧
      ∀ w ∈ closedBall center r, ‖X w / Y w‖ ≤ Real.exp (-(f / 16)) := by
  intro r X Y
  let S := 1 + Real.log f
  let old := 1 / S ^ power
  have Slarge : 16 ≤ S := by dsimp only [S]; linarith only [cutoff, Cnonnegative]
  have Spos := (by norm_num : (0 : ℝ) < 16).trans_le Slarge
  have SNonnegative := Spos.le
  have rOld : r = old / S := by
    change 1 / S ^ (power + 1) = (1 / S ^ power) / S
    rw [pow_succ, div_div]
  have oldPos : 0 < old := by dsimp only [old]; positivity
  have oldLe : old ≤ 1 := by
    dsimp only [old]
    exact (div_le_one (pow_pos Spos _)).mpr (one_le_pow₀ (by linarith only [Slarge]))
  have half : r ≤ old / 2 := by
    rw [rOld]
    exact div_le_div_of_nonneg_left oldPos.le (by norm_num) (by linarith only [Slarge])
  have tiny : r ≤ 1 / 8 := by
    rw [rOld]
    calc
      _ ≤ old / 16 := div_le_div_of_nonneg_left oldPos.le (by norm_num) Slarge
      _ ≤ 1 / 8 := by linarith only [oldLe]
  have contained : closedBall center r ⊆ closedBall center old :=
    closedBall_subset_closedBall (half.trans (by linarith only [oldPos.le]))
  have yPositive := (Real.exp_pos (3 * f / 4)).trans_le largeY
  have yNe : (y : ℂ) ≠ 0 := by exact_mod_cast yPositive.ne'
  have Xanal : AnalyticOnNhd ℂ X (closedBall center r) := fun w _ =>
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).cexp')
  have Yanal : AnalyticOnNhd ℂ Y (closedBall center r) := fun w hit =>
    analyticAt_const.mul (((analytic w (contained hit)).sub analyticAt_const).cexp')
  refine ⟨Xanal, Yanal, fun w _ => mul_ne_zero yNe (Complex.exp_ne_zero _), ?_, ?_⟩
  · intro w hit
    have move := (mem_closedBall.mp hit).trans tiny
    rw [dist_eq_norm] at move
    have h : (w - center).re ≤ 1 := by
      linarith only [(le_abs_self (w - center).re).trans ((Complex.abs_re_le_norm _).trans move)]
    change ‖(x : ℂ) * Complex.exp (w - center)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg xNonnegative, Complex.norm_exp, mul_comm x]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) xNonnegative
  · intro w hit
    have move := mem_closedBall.mp hit
    have inner : w ∈ closedBall center (old / 2) := mem_closedBall.mpr (move.trans half)
    rw [dist_eq_norm] at move
    have displacement := norm_log_displacement_of_closedBall oldPos analytic bound inner
    have relative : ‖L w - L center‖ ≤ f / 8 := by
      have fPos : 0 < f := (by norm_num : (0 : ℝ) < 2).trans_le fLarge
      refine displacement.trans ((mul_le_mul_of_nonneg_left move (by positivity)).trans ?_)
      rw [rOld]
      calc
        _ = 2 * C * f / S := by field_simp [oldPos.ne', Spos.ne'] <;> ring
        _ ≤ _ := by
          apply (div_le_iff₀ Spos).mpr
          have affordable : 16 * C ≤ S := by dsimp only [S]; linarith only [cutoff]
          nlinarith only [mul_le_mul_of_nonneg_right affordable fPos.le]
    exact norm_entireCap_small_ratio xNonnegative fLarge smallX largeY (move.trans tiny) relative

/-- The uniform numerical floor pays the derivatives of the small-cap
correction by the explicit uncapped value, throughout the half-disk
of the terminal logarithm. Source: `02-flags.tex:426–447,519–532`. -/
theorem preparedCapCorrection_jet_of_paid_radius {L : ℂ → ℂ} {center z : ℂ} {f x y C : ℝ}
    (fLarge : 2 ≤ f) (Cnonnegative : 0 ≤ C) (cutoff : 16 * (1 + C) ≤ 1 + Real.log f)
    (xNonnegative : 0 ≤ x) (smallX : x ≤ Real.exp (f / 2)) (largeY : Real.exp (3 * f / 4) ≤ y)
    (power order : ℕ)
    (analytic : AnalyticOnNhd ℂ L (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖L w‖ ≤ C * f)
    (inside : z ∈ closedBall center (1 / (1 + Real.log f) ^ (power + 1) / 2))
    (pays : (order.factorial : ℝ) * (Real.exp 1 * 2 ^ order) *
      (1 + Real.log f) ^ ((power + 1) * order) * Real.exp (-(f / 16)) ≤ 1) :
    let X := fun w => (x : ℂ) * Complex.exp (w - center)
    let Y := fun w => (y : ℂ) * Complex.exp (L w - L center)
    ‖iteratedDeriv order (fun w => Y w * (1 - Complex.exp (-(X w / Y w))) - X w) z‖ ≤ x := by
  intro X Y
  obtain ⟨hx, hy, nonzero, xBound, ratio⟩ :=
    preparedCapCorrection_control_on_disk fLarge Cnonnegative cutoff xNonnegative smallX largeY power analytic bound
  let r := 1 / (1 + Real.log f) ^ (power + 1)
  have fPositive : 0 < f := (by norm_num : (0 : ℝ) < 2).trans_le fLarge
  have Lpositive : 0 < 1 + Real.log f := by
    linarith only [Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans fLarge)]
  have radius : 0 < r := by dsimp only [r]; positivity
  have result := norm_entireCapCorrection_jet_on_disk radius (show 0 ≤ Real.exp 1 * x by positivity)
    (show 0 ≤ f / 16 by positivity) hx hy nonzero xBound ratio inside order
  refine result.trans ?_
  have inverse : (r / 2)⁻¹ = 2 * (1 + Real.log f) ^ (power + 1) := by
    dsimp only [r]
    rw [inv_div, div_div_eq_mul_div, div_one]
  rw [div_eq_mul_inv, ← inv_pow, inverse, mul_pow, ← pow_mul]
  have pay := mul_le_mul_of_nonneg_right pays xNonnegative
  linarith only [pay]

#print axioms preparedCap_polylog_mul_exp_le_one
#print axioms preparedCapCorrection_control_on_disk
#print axioms preparedCapCorrection_jet_of_paid_radius

end Hilbert16.CleanRoom
