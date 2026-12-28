import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskJets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
/-! # Finite jets within the prepared angular ranges -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- A fixed angular width fits the half-disk of its logarithm as
soon as the common real clock pays the reciprocal logarithmic radius.
Source: `02-flags.tex:369–385,508–552`. -/
theorem angularSegment_mem_preparedLogDisk (power : ℕ) {u v f speed width : ℝ}
    (fLarge : 1 ≤ f) (speedLower : f / 2 ≤ speed) (nonnegative : 0 ≤ width)
    (height : |v| ≤ width / speed)
    (pays : 4 * width * (1 + Real.log f) ^ power ≤ f) :
    (u : ℂ) + Complex.I * (v : ℂ) ∈ closedBall (u : ℂ) (1 / (1 + Real.log f) ^ power / 2) := by
  let L := (1 + Real.log f) ^ power
  have fPositive := zero_lt_one.trans_le fLarge
  have speedPositive : 0 < speed := by linarith only [fPositive, speedLower]
  have Lpositive : 0 < L := by
    dsimp only [L]
    have := Real.log_nonneg fLarge
    positivity
  apply mem_closedBall.mpr
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ width / speed := height
    _ ≤ width / (f / 2) := div_le_div_of_nonneg_left nonnegative (half_pos fPositive) speedLower
    _ = (2 * width) / f := by ring
    _ ≤ _ := by
      change 2 * width / f ≤ 1 / L / 2
      rw [div_div]
      apply (div_le_div_iff₀ fPositive (mul_pos Lpositive two_pos)).mpr
      linarith only [pays]

/-- Every derivative of the restriction to a unit real line through
the prepared half-disk has the same norm bound as the complex jet.
Source: `02-flags.tex:369–385,508–552`. -/
theorem norm_realLineJet_le_of_preparedLogDisk {g : ℂ → ℂ} {center d a : ℂ} {f C x : ℝ}
    (fLarge : 1 ≤ f) (Cnonnegative : 0 ≤ C) (power order : ℕ)
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f)
    (inside : d + (x : ℂ) * a ∈ closedBall center (1 / (1 + Real.log f) ^ power / 2))
    (direction : ‖a‖ = 1) (r : ℕ) (hr : r ≤ order) :
    ‖realJet r (fun t : ℝ => g (d + (t : ℂ) * a)) x‖ ≤
      ((order.factorial : ℝ) * C * 2 ^ order) * f * (1 + Real.log f) ^ (power * order) := by
  have radiusNonnegative : 0 ≤ 1 / (1 + Real.log f) ^ power := by
    have := Real.log_nonneg fLarge
    positivity
  have source : AnalyticAt ℂ g (d + (x : ℂ) * a) :=
    analytic _ (closedBall_subset_closedBall (by linarith only [radiusNonnegative]) inside)
  rw [holomorphicLine_realJet (isOpen_analyticAt ℂ g) (fun _ hz => hz) x a d r source,
    norm_mul, norm_pow, direction, one_pow, one_mul]
  exact norm_iteratedDeriv_le_of_preparedLogDisk fLarge Cnonnegative power order analytic bound inside r hr

/-- Exponentiating a logarithm with a prepared disk gives horizontal
and vertical jets bounded exponentially in the original logarithm.
Use the disk of the logarithm itself for Cauchy's estimate.
Source: `02-flags.tex:389–404,508–552`. -/
theorem norm_exp_realLineJet_le_of_preparedLogDisk {g : ℂ → ℂ} {center d a : ℂ} {f C x : ℝ}
    (fLarge : 1 ≤ f) (power order : ℕ)
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f)
    (inside : d + (x : ℂ) * a ∈ closedBall center (1 / (1 + Real.log f) ^ power / 2))
    (direction : ‖a‖ = 1) (r : ℕ) (hr : r ≤ order) :
    ‖realJet r (fun t : ℝ => Complex.exp (g (d + (t : ℂ) * a))) x‖ ≤
      Real.exp ((C + (order.factorial : ℝ) * 2 ^ order + (power * order : ℕ)) * f) := by
  let z := d + (x : ℂ) * a
  let L := 1 + Real.log f
  let R := 1 / L ^ power
  let G := fun w => Complex.exp (g w)
  let N := (order.factorial : ℝ) * 2 ^ order
  have Lpos : 0 < L := by dsimp only [L]; have := Real.log_nonneg fLarge; positivity
  have Rpos : 0 < R := by dsimp only [R]; positivity
  have covers : closedBall z (R / 2) ⊆ closedBall center R := by
    intro w hit
    exact mem_closedBall.mpr ((dist_triangle w z center).trans
      (by linarith only [mem_closedBall.mp hit, mem_closedBall.mp inside]))
  have anal : AnalyticOnNhd ℂ G (closedBall z (R / 2)) := fun w hit =>
    (analytic w (covers hit)).cexp'
  have size (w : ℂ) (hit : w ∈ closedBall z (R / 2)) : ‖G w‖ ≤ Real.exp (C * f) := by
    rw [show ‖G w‖ = Real.exp (g w).re from Complex.norm_exp _]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (bound w (covers hit))))
  rw [holomorphicLine_realJet (isOpen_analyticAt ℂ G) (fun _ hz => hz) x a d r
    (anal z (mem_closedBall_self (half_pos Rpos).le)), norm_mul, norm_pow, direction, one_pow, one_mul]
  have cauchy := norm_iteratedDeriv_le_of_closedBall (half_pos Rpos) anal.differentiableOn size r
  have inverses : (R / 2)⁻¹ = 2 * L ^ power := by dsimp only [R]; rw [inv_div, div_div_eq_mul_div, div_one]
  rw [div_eq_mul_inv, ← inv_pow, inverses] at cauchy
  have base : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg fLarge]
  have grow : 1 ≤ 2 * L ^ power := by linarith only [one_le_pow₀ (n := power) base]
  have factorial : (r.factorial : ℝ) ≤ (order.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
  have fPositive := zero_lt_one.trans_le fLarge
  have logLeExp : L ≤ Real.exp f := by
    dsimp only [L]
    linarith only [Real.log_le_sub_one_of_pos fPositive, Real.add_one_le_exp f]
  have LN := pow_le_pow_left₀ Lpos.le logLeExp (power * order)
  have increaseN : N ≤ N * f := by
    exact (le_mul_iff_one_le_right (show 0 < N by dsimp only [N]; positivity)).mpr fLarge
  have paidN : N ≤ Real.exp (N * f) :=
    (by linarith only [Real.add_one_le_exp N] : N ≤ Real.exp N).trans (Real.exp_le_exp.mpr increaseN)
  calc
    _ ≤ ((order.factorial : ℝ) * Real.exp (C * f)) * (2 * L ^ power) ^ order :=
      cauchy.trans (mul_le_mul (mul_le_mul_of_nonneg_right factorial (Real.exp_pos _).le)
        (pow_le_pow_right₀ grow hr) (by positivity) (by positivity))
    _ = Real.exp (C * f) * N * L ^ (power * order) := by
      dsimp only [N]
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ Real.exp (C * f) * Real.exp (N * f) * Real.exp f ^ (power * order) :=
      mul_le_mul (mul_le_mul_of_nonneg_left paidN (Real.exp_pos _).le) LN (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul f (power * order), ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

#print axioms angularSegment_mem_preparedLogDisk
#print axioms norm_realLineJet_le_of_preparedLogDisk
#print axioms norm_exp_realLineJet_le_of_preparedLogDisk

end Hilbert16.CleanRoom
