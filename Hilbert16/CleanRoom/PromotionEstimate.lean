import Hilbert16.CleanRoom.ThicknessEstimate
/-! # The tangent estimate for a promoted coordinate

Subtract from the center tangent the inverse image of the
distinguished residual column. The difference is controlled by
the lower physical output and the comparison error. In the full
input tangent this leaves only the corresponding record derivative
at fixed physical output. Recover the residual from the transverse
equation before applying the center inverse a second time.
Source: `05-elimination.tex:334–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def promotionLossConstant (A B C : ℝ) : ℝ := A * (1 + C * (2 + B * A))

theorem promotion_tangent_bound {w s A B C x d u h t δ : ℝ}
    (hw : 0 < w) (wle : w ≤ 1) (hs : 0 < s) (sle : s ≤ 1)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (center : w * x ≤ A * (h + δ * x + u))
    (lower : w * d ≤ A * (h + δ * x))
    (records : t ≤ h + B * d + δ * x)
    (transverse : s * u ≤ C * (h + t))
    (small : promotionLossConstant A B C * δ ≤ w ^ 2 * s / 2) :
    x ≤ (2 * promotionLossConstant A B C) * (w ^ 2 * s)⁻¹ * h := by
  let D := promotionLossConstant A B C
  let F := h + δ * x
  have pos : 0 ≤ F := by unfold F; positivity
  have hle : w * h ≤ F :=
    (mul_le_of_le_one_left hh wle).trans (le_add_of_nonneg_right (mul_nonneg hd hx))
  have tle : w * t ≤ (1 + B * A) * F := by
    calc
      w * t ≤ w * (F + B * d) := mul_le_mul_of_nonneg_left (by unfold F; linarith) hw.le
      _ = w * F + B * (w * d) := by ring
      _ ≤ F + B * (A * F) := add_le_add (mul_le_of_le_one_left pos wle)
        (mul_le_mul_of_nonneg_left lower hB)
      _ = (1 + B * A) * F := by ring
  have ule : w * s * u ≤ C * (2 + B * A) * F := by
    calc
      w * s * u = w * (s * u) := mul_assoc _ _ _
      _ ≤ w * (C * (h + t)) := mul_le_mul_of_nonneg_left transverse hw.le
      _ = C * (w * h + w * t) := by ring
      _ ≤ C * (F + (1 + B * A) * F) := mul_le_mul_of_nonneg_left (add_le_add hle tle) hC
      _ = C * (2 + B * A) * F := by ring
  have prod : 0 < w ^ 2 * s := by positivity
  have total : w ^ 2 * s * x ≤ D * F := by
    calc
      w ^ 2 * s * x = (w * s) * (w * x) := by ring
      _ ≤ (w * s) * (A * (F + u)) := mul_le_mul_of_nonneg_left center (mul_pos hw hs).le
      _ = A * (w * s * F + w * s * u) := by ring
      _ ≤ A * (F + C * (2 + B * A) * F) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_left pos ((mul_le_of_le_one_left hs.le wle).trans sle)) ule) hA.le
      _ = D * F := by unfold D promotionLossConstant; ring
  have paid : D * δ * x ≤ w ^ 2 * s / 2 * x := mul_le_mul_of_nonneg_right small hx
  change x ≤ 2 * D * (w ^ 2 * s)⁻¹ * h
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ prod]
  unfold F at total
  linarith

#print axioms promotion_tangent_bound

end Hilbert16.CleanRoom
