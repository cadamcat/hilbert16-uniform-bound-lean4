import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
/-! # Finite-order real jet bounds for an affine logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagPaths

/-- Uniform jets of the later logarithms and the background give jets of the
positive affine row, measured in the row's own value. The leading log floor
is independent of the functions and of the real point.
Source: `02-flags.tex:338–364,366–387,409–424`. -/
theorem initialAffine_jets_of_control_exists {m : ℕ} (c : Fin m → ℝ) (lead : Fin m)
    (positive : 0 < c lead) {B M : ℝ} (rateCap : 0 ≤ B) (backgroundCap : 0 ≤ M) (p N : ℕ) :
    ∃ (constant floor : ℝ) (power : ℕ), 0 ≤ constant ∧
      ∀ (f : Fin m → ℝ → ℝ) (β : ℝ → ℝ) (u : ℝ), AffineHyp c f β lead u →
        (∀ l, Smooth (f l)) → Smooth β → floor ≤ f lead u →
        (∀ l, lead ≤ l → 1 ≤ f l u) → (∀ l, lead ≤ l → f l u ≤ f lead u) →
        (∀ l, lead ≤ l → JetsAt N B p (f l) u) →
        (∀ r, 1 ≤ r → r ≤ N → |iteratedDeriv r β u| ≤ M) →
        JetsAt N constant power (affSum c f β) u := by
  let fraction := min 1 (3 / 4 * c lead)
  have fractionPositive : 0 < fraction := lt_min one_pos (by positivity)
  have fractionLe : fraction ≤ 1 := min_le_left _ _
  let expCap := (N.factorial : ℝ) * 4 ^ N * (1 + B) ^ N
  let power := N * (p + 1)
  let scaleCap := coeffMass c * expCap + M
  have expCapNonnegative : 0 ≤ expCap := by dsimp [expCap]; positivity
  have scaleCapNonnegative : 0 ≤ scaleCap :=
    add_nonneg (mul_nonneg (coeffMass_nonneg c) expCapNonnegative) backgroundCap
  let floor := Real.log (1 / (fraction * fraction))
  refine ⟨scaleCap / fraction * 2 ^ power, floor, power, by positivity, ?_⟩
  intro f β u control smooth smoothBg late referenceOne ordered jets background
  have scaleOne : 1 ≤ Real.exp (f lead u) :=
    Real.one_le_exp (zero_le_one.trans (referenceOne lead le_rfl))
  have scaleBound : fraction * Real.exp (f lead u) ≤ affSum c f β u :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (affSum_bounds control).1
  have big := Real.exp_le_exp.mpr late
  rw [show Real.exp floor = 1 / (fraction * fraction) from Real.exp_log (by positivity)] at big
  have rowBound : 1 / fraction ≤ affSum c f β u := by
    calc
      1 / fraction = fraction * (1 / (fraction * fraction)) := by field_simp [fractionPositive.ne']
      _ ≤ fraction * Real.exp (f lead u) := mul_le_mul_of_nonneg_left big fractionPositive.le
      _ ≤ _ := scaleBound
  have expJets (l : Fin m) (after : lead ≤ l) :
      JetsAt N expCap power (fun v => Real.exp (f l v)) u :=
    (jets l after).exp (referenceOne l after) (smooth l) rateCap
  have rowJets := affSum_jets smooth smoothBg control.before expCapNonnegative backgroundCap expJets
    ordered (fun l after => zero_le_one.trans (referenceOne l after)) background
  exact jetsAt_of_le_mul fractionPositive fractionLe scaleBound scaleOne rowBound scaleCapNonnegative rowJets

#print axioms initialAffine_jets_of_control_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
