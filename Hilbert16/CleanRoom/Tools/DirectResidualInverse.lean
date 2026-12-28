import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ThicknessEstimate
/-! # The inverse estimate for a single residual

All independent tangent coordinates other than the residual are
controlled by the old ordinary inverse. The residual is solved
from the differentiated signed width equation. Its nonzero
partial derivative, together with the upper bound for the other
columns, pays the remaining inverse loss.
Source: `05-elimination.tex:100–175,334–381,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The derivative of the sole scalar equation controls the missing
column after the other independent inputs have been estimated. -/
theorem direct_residual_inverse_bound {N M : ℕ} (f : Space N →L[ℝ] Space N)
    (g : Space N → Space M) (D : Space M →L[ℝ] ℝ) (ξ : Fin M)
    {s A B : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (lower : s ≤ |D (Pi.single ξ 1)|) (upper : ‖D‖ ≤ B)
    (same : ∀ v, ‖v‖ ≤ ‖g v‖)
    (other : ∀ v, ‖g v - g v ξ • (Pi.single ξ 1 : Space M)‖ ≤ A * ‖f v‖)
    (equation : ∀ v, D (g v) = 0) :
    f.IsInvertible ∧ ‖f.inverse‖ ≤ A * (1+B/s) := by
  refine inverse_of_lower_bound f (by positivity) fun v => ?_
  let e : Space M := Pi.single ξ 1
  let u := g v ξ
  let r := g v - u • e
  have split : g v = r + u • e := (sub_add_cancel _ _).symm
  have eSmall : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases hj : j = ξ <;> simp [e,Pi.single_apply,hj]
  have normSplit : ‖g v‖ ≤ ‖r‖ + |u| := by
    calc
      ‖g v‖ = ‖r + u • e‖ := congrArg norm split
      _ ≤ ‖r‖ + ‖u • e‖ := norm_add_le _ _
      _ ≤ ‖r‖ + |u| := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) eSmall) _
  have row : D r = -(u * D e) := by
    simp only [r,map_sub,map_smul,smul_eq_mul,equation,zero_sub]
  have residual : s * |u| ≤ B * ‖r‖ := by
    calc
      s * |u| ≤ |D e| * |u| := mul_le_mul_of_nonneg_right lower (abs_nonneg _)
      _ = |D r| := by rw [row,abs_neg,abs_mul,mul_comm]
      _ ≤ ‖D‖ * ‖r‖ := by simpa only [Real.norm_eq_abs] using D.le_opNorm r
      _ ≤ B * ‖r‖ := mul_le_mul_of_nonneg_right upper (norm_nonneg _)
  have paid : |u| ≤ B/s * ‖r‖ := by
    have bound : |u| ≤ (B * ‖r‖) / s := (le_div_iff₀ hs).mpr (by rwa [mul_comm])
    rwa [mul_div_right_comm] at bound
  calc
    ‖v‖ ≤ ‖g v‖ := same v
    _ ≤ ‖r‖ + |u| := normSplit
    _ ≤ (1+B/s) * ‖r‖ := by linarith
    _ ≤ (1+B/s) * (A * ‖f v‖) := mul_le_mul_of_nonneg_left (other v) (by positivity)
    _ = A * (1+B/s) * ‖f v‖ := by ring

#print axioms direct_residual_inverse_bound

end Hilbert16.CleanRoom
