import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
/-! # Lower real growth of affine exponential rows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagPaths

/-- The derivative of an affine row is at least half the row value when
the leading child's rate pays for the row coefficient mass.
Source: `02-flags.tex:366–387,409–424`. -/
theorem initialAffine_half_growth {m : ℕ} {c : Fin m → ℝ} {lead : Fin m}
    {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ} {u : ℝ}
    (smooth : ∀ l, Smooth (f l)) (smoothBg : Smooth β) (control : AffineHyp c f β lead u)
    (large : 4 * coeffMass c / (3 * c lead) ≤ deriv (f lead) u) :
    affSum c f β u / 2 ≤ deriv (affSum c f β) u := by
  have positive := control.lead_pos
  have cost : coeffMass c ≤ 3 / 4 * c lead * deriv (f lead) u := by
    calc
      coeffMass c = 3 / 4 * c lead * (4 * coeffMass c / (3 * c lead)) := by
        field_simp [positive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)
  have funded := mul_le_mul_of_nonneg_right cost (Real.exp_pos (f lead u)).le
  have val := (affSum_bounds control).2
  have growth := (affSum_deriv_bounds smooth smoothBg control).1
  linarith only [funded, val, growth]

/-- Bounded real background value and rate fit the affine remainder estimates
above one leading-log floor and one floor for the later gaps.
Source: `02-flags.tex:366–387,409–424`. -/
theorem initialAffine_growth_control_exists {m : ℕ} (c : Fin m → ℝ) (lead : Fin m)
    (before : ∀ l, l < lead → c l = 0) (positive : 0 < c lead) {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (f : Fin m → ℝ → ℝ) (β : ℝ → ℝ) (u : ℝ), floor ≤ f lead u →
      (∀ l, lead < l → floor ≤ f lead u - f l u) →
      1 ≤ deriv (f lead) u →
      (∀ l, lead < l → deriv (f l) u ≤ deriv (f lead) u) →
      (∀ l, lead ≤ l → 0 ≤ deriv (f l) u) → |β u| ≤ M → |deriv β u| ≤ M →
      AffineHyp c f β lead u := by
  let magnitude := Real.log (8 * (M + 1) / c lead)
  let separation := -Real.log (affRatio c lead)
  refine ⟨max magnitude separation, ?_⟩
  intro f β u real gaps rate ordered nonnegative value derivative
  have expFloor := Real.exp_le_exp.mpr ((le_max_left magnitude separation).trans real)
  rw [show Real.exp magnitude = 8 * (M + 1) / c lead from Real.exp_log (by positivity)] at expFloor
  have funded : M ≤ c lead / 8 * Real.exp (f lead u) := by
    have bound := (div_le_iff₀ positive).mp expFloor
    linarith only [bound]
  refine ⟨before, positive, ?_, ordered, nonnegative, value.trans funded, ?_⟩
  · intro l later
    have sep := (le_max_right magnitude separation).trans (gaps l later)
    have logs : f l u ≤ f lead u + Real.log (affRatio c lead) := by
      dsimp only [separation] at sep
      linarith only [sep]
    simpa only [Real.exp_add, Real.exp_log (affRatio_pos positive), mul_comm] using
      Real.exp_le_exp.mpr logs
  · refine (derivative.trans funded).trans ?_
    have product := mul_le_mul_of_nonneg_left rate
      (show 0 ≤ c lead / 8 * Real.exp (f lead u) by positivity)
    simpa only [mul_one, mul_assoc] using product

#print axioms initialAffine_half_growth
#print axioms initialAffine_growth_control_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
