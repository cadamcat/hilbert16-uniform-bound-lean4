import Hilbert16.FlagPaths.CxGood
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
/-! # Rate control in the comparable and saturated cap regimes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagPaths

/-- When the input is at least a quarter of the cap scale, differentiating
the real cap detects the cap child's rate relative to the logarithm gap.
Source: `02-flags.tex:305–322,470–492`. -/
theorem initialCap_child_rate_of_gap_rate
    {x₀ a τ : ℝ} {f : ℝ → ℝ} (inputPositive : 0 < x₀) (tuningPositive : 0 < τ)
    (smooth : Smooth f) {u C : ℝ} {p : ℕ} (childRate : 0 ≤ deriv f u)
    (ratio : 1 / 4 ≤ expGap x₀ a u / (τ * Real.exp (f u)))
    (gapRate : deriv (capFun x₀ a τ f) u ≤ C * capFun x₀ a τ f u * plog p (capFun x₀ a τ f u)) :
    deriv f u ≤ 81 * C * plog p (capFun x₀ a τ f u) := by
  let x := expGap x₀ a u
  let y := τ * Real.exp (f u)
  let r := x / y
  let g := capFun x₀ a τ f u
  have rQuarter : (1 / 4 : ℝ) ≤ r := ratio
  have rNonnegative : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans rQuarter
  have positiveY : 0 < y := capValue_pos tuningPositive u
  have positiveGap : 0 < g := capFun_pos inputPositive tuningPositive u
  have polynomial : 1 + r ≤ 80 / 81 * (1 + r / 2) ^ 2 := by
    have product := mul_nonneg (show 0 ≤ 4 * r - 1 by linarith only [rQuarter])
      (show 0 ≤ 5 * r + 1 by linarith only [rNonnegative])
    nlinarith only [product]
  have square : (1 + r / 2) ^ 2 ≤ Real.exp r := by
    have half := Real.add_one_le_exp (r / 2)
    calc
      _ ≤ Real.exp (r / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [rNonnegative]) (by linarith only [half]) _
      _ = Real.exp r := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have paid : (1 + r) * Real.exp (-r) ≤ 80 / 81 := by
    calc
      _ ≤ (80 / 81 * Real.exp r) * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right
          (polynomial.trans (mul_le_mul_of_nonneg_left square (by norm_num))) (Real.exp_pos _).le
      _ = 80 / 81 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have gapEq : g = y * (1 - Real.exp (-r)) := rfl
  have gapLe : g ≤ y := capFun_le_right inputPositive tuningPositive u
  have coefficient : g / 81 ≤ g - y * Real.exp (-r) * r := by
    have funded := mul_le_mul_of_nonneg_left paid positiveY.le
    linarith only [funded, gapLe, gapEq]
  have formula := deriv_capFun (a := a) inputPositive tuningPositive smooth u
  change deriv (capFun x₀ a τ f) u =
    deriv f u * g + y * Real.exp (-r) * r * (1 - deriv f u) at formula
  have derivative : g / 81 * deriv f u ≤ deriv (capFun x₀ a τ f) u := by
    have funded := mul_le_mul_of_nonneg_right coefficient childRate
    have remainder : 0 ≤ y * Real.exp (-r) * r := by positivity
    linarith only [funded, remainder, formula]
  change deriv (capFun x₀ a τ f) u ≤ C * g * plog p g at gapRate
  have bound : g * deriv f u ≤ g * (81 * C * plog p g) := by
    linarith only [derivative, gapRate]
  exact le_of_mul_le_mul_left bound positiveGap

/-- A large left logarithm and a jet bound on the real cap gap make the
child's angular speed small wherever the input is comparable to or larger
than the cap value. Source: `02-flags.tex:305–322,366–387,470–492`. -/
theorem initialCap_child_angle_of_gap_rate_exists {C W : ℝ}
    (cap : 0 ≤ C) (p : ℕ) :
    ∃ floor : ℝ, ∀ {x₀ a τ : ℝ} {f : ℝ → ℝ}, 0 < x₀ → 0 < τ → Smooth f →
      ∀ {u F Λ w : ℝ}, floor ≤ F → 1 ≤ capFun x₀ a τ f u → capFun x₀ a τ f u ≤ F →
      F / 2 ≤ Λ → |w| * Λ ≤ W → 0 ≤ deriv f u →
      1 / 4 ≤ expGap x₀ a u / (τ * Real.exp (f u)) →
      deriv (capFun x₀ a τ f) u ≤ C * capFun x₀ a τ f u * plog p (capFun x₀ a τ f u) →
      |w| * deriv f u ≤ 1 / 4 := by
  obtain ⟨floor, small⟩ := eventually_plog_div_le (162 * W * C) p (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨floor, ?_⟩
  intro x₀ a τ f inputPositive tuningPositive smooth u F Λ w late gapOne gapBelow
    leftRate angular childRate ratio gapRate
  have fPositive : 0 < F := zero_lt_one.trans_le (gapOne.trans gapBelow)
  have rate := initialCap_child_rate_of_gap_rate inputPositive tuningPositive smooth childRate ratio gapRate
  have rateLe : deriv f u ≤ 81 * C * plog p F :=
    rate.trans (mul_le_mul_of_nonneg_left (plog_mono gapOne gapBelow p) (by positivity))
  have angle : |w| * F ≤ 2 * W := by
    have below := mul_le_mul_of_nonneg_left leftRate (abs_nonneg w)
    linarith only [below, angular]
  have factor : 0 ≤ 81 * C * plog p F := mul_nonneg (by positivity) (plog_nonneg (gapOne.trans gapBelow) p)
  have paid : 162 * W * C * plog p F ≤ (1 / 4 : ℝ) * F := small F late
  have key := mul_le_mul_of_nonneg_right angle factor
  have result : (|w| * deriv f u) * F ≤ (1 / 4 : ℝ) * F := by
    have upper := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rateLe (abs_nonneg w)) fPositive.le
    linarith only [paid, key, upper]
  exact le_of_mul_le_mul_right result fPositive

#print axioms initialCap_child_rate_of_gap_rate
#print axioms initialCap_child_angle_of_gap_rate_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
