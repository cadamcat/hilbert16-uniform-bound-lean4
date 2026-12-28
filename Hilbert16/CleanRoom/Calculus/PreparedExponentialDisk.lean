import Hilbert16.CleanRoom.Calculus.PreparedDependentDisk
/-! # Prepared disks through the retained exponential towers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- Increasing the positive real scale or the polylogarithmic order
shrinks the prepared disk. Source: `02-flags.tex:508–529`. -/
theorem preparedLogDisk_mono (center : ℂ) {f g : ℝ} (fLarge : 1 ≤ f) (order : f ≤ g)
    {p q : ℕ} (powers : p ≤ q) :
    closedBall center (1 / (1 + Real.log g) ^ q) ⊆ closedBall center (1 / (1 + Real.log f) ^ p) := by
  have fPositive := zero_lt_one.trans_le fLarge
  have base : 1 ≤ 1 + Real.log f := by linarith only [Real.log_nonneg fLarge]
  have larger : 1 + Real.log f ≤ 1 + Real.log g := add_le_add le_rfl (Real.log_le_log fPositive order)
  have pay : (1 + Real.log f) ^ p ≤ (1 + Real.log g) ^ q :=
    (pow_le_pow_left₀ (zero_le_one.trans base) larger p).trans
      (pow_le_pow_right₀ (base.trans larger) powers)
  intro w hit
  apply mem_closedBall.mpr
  exact (mem_closedBall.mp hit).trans (one_div_le_one_div_of_le (by positivity) pay)

/-- Exponentiation consumes two additional powers of the prepared
logarithmic radius and bounds the complex modulus by the real value
times a fixed constant. Source: `02-flags.tex:508–529`. -/
theorem preparedLogDisk_exp {g : ℂ → ℂ} {center : ℂ} {f C : ℝ}
    (fLarge : 1 ≤ f) (constant : Real.exp 1 ≤ C) (cutoff : 2 * (1 + C) ≤ 1 + f)
    (power : ℕ) (centerValue : g center = (f : ℂ))
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f) :
    let E := closedBall center (1 / (1 + Real.log (Real.exp f)) ^ (power + 2))
    AnalyticOnNhd ℂ (fun w => Complex.exp (g w)) E ∧
      ∀ w ∈ E, ‖Complex.exp (g w)‖ ≤ C * Real.exp f := by
  intro E
  have increase : f ≤ Real.exp f := by linarith only [Real.add_one_le_exp f]
  have expLarge := fLarge.trans increase
  have nonnegative : 0 ≤ C := (Real.exp_pos 1).le.trans constant
  have refineDisk : E ⊆ closedBall center (1 / (1 + Real.log f) ^ power) :=
    preparedLogDisk_mono center fLarge increase (by omega)
  refine ⟨fun z hz => (analytic z (refineDisk hz)).cexp', ?_⟩
  intro z hz
  have comparable : (4 : ℝ) * Real.exp f / 4 ≤ Real.exp f := by ring_nf; exact le_rfl
  have pays : 2 * (1 + C) * (1 + |Real.log ((4 : ℝ) / 4)|) ^ (power + 1) ≤ 1 + Real.log (Real.exp f) := by
    simpa only [div_self (by norm_num : (4 : ℝ) ≠ 0), Real.log_one, abs_zero, add_zero, one_pow, mul_one,
      Real.log_exp] using cutoff
  have close := norm_laterLog_displacement_of_leadingValue (by norm_num : (0 : ℝ) < 4)
    nonnegative fLarge expLarge power comparable pays analytic bound hz
  have reClose := (Complex.abs_re_le_norm (g z - g center)).trans close
  rw [Complex.sub_re, centerValue, Complex.ofReal_re] at reClose
  rw [Complex.norm_exp]
  calc
    _ ≤ Real.exp (f + 1) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp reClose).2])
    _ ≤ _ := by
      rw [add_comm f, Real.exp_add]
      exact mul_le_mul_of_nonneg_right constant (Real.exp_pos f).le

/-- Squaring a positive tower value keeps the disk estimate on the
smaller radius of that squared value. Source: `02-flags.tex:327–336,508–529`. -/
theorem preparedLogDisk_sq {g : ℂ → ℂ} {center : ℂ} {f C : ℝ}
    (fLarge : 1 ≤ f) (Cnonnegative : 0 ≤ C) (power : ℕ)
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f) :
    let E := closedBall center (1 / (1 + Real.log (f ^ 2)) ^ power)
    AnalyticOnNhd ℂ (fun w => g w ^ 2) E ∧ ∀ w ∈ E, ‖g w ^ 2‖ ≤ C ^ 2 * f ^ 2 := by
  intro E
  have grow : f ≤ f ^ 2 := by
    nlinarith only [mul_nonneg (zero_le_one.trans fLarge) (sub_nonneg.mpr fLarge)]
  have fit : E ⊆ closedBall center (1 / (1 + Real.log f) ^ power) :=
    preparedLogDisk_mono center fLarge grow le_rfl
  refine ⟨fun w hit => (analytic w (fit hit)).pow 2, fun w hit => ?_⟩
  rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bound w (fit hit)) _

/-- Every finite exponential tower keeps the same norm constant. Its
order of the disk increases by two at each exponential.
Source: `02-flags.tex:327–336,508–529`. -/
theorem preparedLogDisk_exp_iterate {g : ℂ → ℂ} {center : ℂ} {f C : ℝ}
    (fLarge : 1 ≤ f) (constant : Real.exp 1 ≤ C) (cutoff : 2 * (1 + C) ≤ 1 + f)
    (power depth : ℕ) (centerValue : g center = (f : ℂ))
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖g w‖ ≤ C * f) :
    let value := (Real.exp^[depth]) f
    let tower := fun w => (Complex.exp^[depth]) (g w)
    let E := closedBall center (1 / (1 + Real.log value) ^ (power + 2 * depth))
    tower center = (value : ℂ) ∧ f ≤ value ∧
      AnalyticOnNhd ℂ tower E ∧ ∀ w ∈ E, ‖tower w‖ ≤ C * value := by
  induction depth with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, Nat.mul_zero, Nat.add_zero] using
      And.intro centerValue (And.intro (le_refl f) (And.intro analytic bound))
  | succ depth ih =>
    obtain ⟨realCenter, bigger, localAnalytic, localBound⟩ := ih
    let value := (Real.exp^[depth]) f
    let tower := fun w => (Complex.exp^[depth]) (g w)
    have localCutoff : 2 * (1 + C) ≤ 1 + value := cutoff.trans (add_le_add le_rfl bigger)
    have continuation := preparedLogDisk_exp (fLarge.trans bigger) constant localCutoff
      (power + 2 * depth) (show tower center = (value : ℂ) from realCenter)
      localAnalytic localBound
    have next : f ≤ Real.exp value := bigger.trans (by linarith only [Real.add_one_le_exp value])
    have realNext : Complex.exp (tower center) = (Real.exp value : ℂ) := by
      rw [show tower center = (value : ℂ) from realCenter, Complex.ofReal_exp]
    have exponent : power + 2 * (depth + 1) = power + 2 * depth + 2 := by omega
    simpa only [Function.iterate_succ_apply', exponent, tower, value] using
      And.intro realNext (And.intro next continuation)

#print axioms preparedLogDisk_mono
#print axioms preparedLogDisk_exp
#print axioms preparedLogDisk_sq
#print axioms preparedLogDisk_exp_iterate

end Hilbert16.CleanRoom
