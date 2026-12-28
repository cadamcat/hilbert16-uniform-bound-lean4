import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Hilbert16.EliminationNumerics.Basic
/-! # Lower bounds for the physical Schur complement -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Filter
open scoped Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The width derivative with respect to the records has logarithmic sensitivity.
A power-small fixed-lower record derivative then contributes
at most one half to the Schur numerator.
Source: `05-elimination.tex:362–377,918–929`. -/
theorem eventually_small_log_record_feedback {r : ℕ → ℝ}
    (widthLimit : Tendsto r atTop (𝓝 0)) (widthPositive : ∀ i, 0 < r i)
    (D : ℕ → G →L[ℝ] ℝ) (K : ℕ → G) (N P : ℕ) (powerPositive : 1 ≤ P)
    (C₁ C₂ : ℝ)
    (sensitivity : ∀ᶠ i in atTop, ‖D i‖ ≤ C₁ * (1 + |Real.log (r i)|) ^ N)
    (recordSmall : ∀ᶠ i in atTop, ‖K i‖ ≤ C₂ * r i ^ P) :
    ∀ᶠ i in atTop, |D i (K i)| ≤ 1 / 2 := by
  have small := EliminationNumerics.eventually_logLoss_mul_pow_le
    widthLimit widthPositive N P powerPositive (C₁ * C₂) (1 / 2) (by norm_num)
  filter_upwards [sensitivity, recordSmall, small] with i hD hK hi
  calc
    |D i (K i)| = ‖D i (K i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖D i‖ * ‖K i‖ := (D i).le_opNorm (K i)
    _ ≤ (C₁ * (1 + |Real.log (r i)|) ^ N) * (C₂ * r i ^ P) :=
      mul_le_mul hD hK (norm_nonneg _) ((norm_nonneg _).trans hD)
    _ = (C₁ * C₂) * ((1 + |Real.log (r i)|) ^ N * r i ^ P) := by ring
    _ ≤ 1 / 2 := hi

/-- In both a promotion and a thickness, a direct derivative of
absolute value at least one dominates the correction from the completed
record variation. Small width feedback keeps the denominator a unit.
Source: `05-elimination.tex:359–377,918–929`. -/
theorem schur_width_lower_bound {S width scale feedback direct correction : ℝ}
    (widthPositive : 0 < width) (scaleWidth : |scale| = width)
    (smallFeedback : |feedback| ≤ 1 / 2)
    (directLarge : 1 ≤ |direct|) (smallCorrection : |correction| ≤ 1 / 2)
    (identity : S * (1 - feedback) = scale * (direct + correction)) :
    1 - feedback ≠ 0 ∧
      S = (scale * (direct + correction)) / (1 - feedback) ∧ width / 4 ≤ |S| := by
  have denom : 1 - feedback ≠ 0 := by
    intro zero
    have eq : feedback = 1 := by linarith
    rw [eq, abs_one] at smallFeedback
    linarith
  have numerator : 1 / 2 ≤ |direct + correction| := by
    have triangle := abs_sub_abs_le_abs_sub direct (-correction)
    rw [sub_neg_eq_add, abs_neg] at triangle
    linarith
  have upperDenom : |1 - feedback| ≤ 3 / 2 := by
    calc
      |1 - feedback| ≤ |(1 : ℝ)| + |feedback| := abs_sub _ _
      _ ≤ 3 / 2 := by rw [abs_one]; linarith
  have absolute : |S| * |1 - feedback| = width * |direct + correction| := by
    rw [← abs_mul, identity, abs_mul, scaleWidth]
  have boundTop := mul_le_mul_of_nonneg_left upperDenom (abs_nonneg S)
  have boundBottom := mul_le_mul_of_nonneg_left numerator widthPositive.le
  rw [← absolute] at boundBottom
  have compare := boundBottom.trans boundTop
  exact ⟨denom, (eq_div_iff denom).2 identity, by linarith⟩

#print axioms eventually_small_log_record_feedback
#print axioms schur_width_lower_bound

end Hilbert16.CleanRoom
