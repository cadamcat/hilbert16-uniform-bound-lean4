import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PromotionEstimate
import Hilbert16.CleanRoom.ThicknessEstimate
import Hilbert16.CleanRoom.ThicknessLinear
/-! # The whole inverse Jacobian in a promotion

Use the old inverse only on the lower physical and exogenous
coordinates. Its column at the distinguished residual gives the
fixed-physical-output variation of the center records. The remaining
part has zero distinguished component in the center image.
Source: `05-elimination.tex:334–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M K : ℕ}

theorem promotion_linear_bound {w s A B C δ : ℝ} (f : Space N →L[ℝ] Space N)
    (g : Space M →L[ℝ] Space M) (read : Space N →L[ℝ] Space K)
    (place : Space N → Space M) (ξ : Fin M) (j : Fin K)
    (hw : 0 < w) (wle : w ≤ 1) (hs : 0 < s) (sle : s ≤ 1)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (inverse : g.IsInvertible) (bound : ‖g.inverse‖ ≤ A * w⁻¹)
    (same : ∀ x, ‖x‖ ≤ ‖place x‖)
    (lower : ∀ x, ‖g (place x) - g (place x) ξ • (Pi.single ξ 1 : Space M)‖ ≤
      ‖f x‖ + δ * ‖x‖)
    (records : ∀ x, let u := g (place x) ξ
      ‖read x - u • (Pi.single j 1 : Space K)‖ ≤
        ‖f x‖ + B * ‖place x - g.inverse (u • (Pi.single ξ 1 : Space M))‖ + δ * ‖x‖)
    (transverse : ∀ x, let u := g (place x) ξ
      s * |u| ≤ C * (‖f x‖ + ‖read x - u • (Pi.single j 1 : Space K)‖))
    (small : promotionLossConstant A B C * δ ≤ w ^ 2 * s / 2) :
    f.IsInvertible ∧ ‖f.inverse‖ ≤ (2 * promotionLossConstant A B C) * (w ^ 2 * s)⁻¹ := by
  have inv (y : Space M) : w * ‖g.inverse y‖ ≤ A * ‖y‖ := by
    calc
      w * ‖g.inverse y‖ ≤ w * (A * w⁻¹ * ‖y‖) := mul_le_mul_of_nonneg_left
        ((g.inverse.le_opNorm y).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) hw.le
      _ = A * ‖y‖ := by field_simp
  refine inverse_of_lower_bound f (by unfold promotionLossConstant; positivity) (fun x => ?_)
  let u := g (place x) ξ
  let col := u • (Pi.single ξ 1 : Space M)
  have column : ‖col‖ ≤ |u| := by
    rw [show col = u • (Pi.single ξ 1 : Space M) from rfl, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
    intro i
    by_cases h : i = ξ <;> simp [Pi.single_apply, h]
  refine promotion_tangent_bound hw wle hs sle hA hB hC (norm_nonneg _) (norm_nonneg _)
    hd ?_ ?_ (records x) (transverse x) small
  · have total : ‖g (place x)‖ ≤ ‖f x‖ + δ * ‖x‖ + |u| := by
      calc
        ‖g (place x)‖ = ‖(g (place x) - col) + col‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (lower x) column)
    have h := inv (g (place x))
    rw [inverse.inverse_apply_self] at h
    exact (mul_le_mul_of_nonneg_left (same x) hw.le).trans (h.trans (mul_le_mul_of_nonneg_left total hA.le))
  · have h := inv (g (place x) - col)
    rw [map_sub, inverse.inverse_apply_self] at h
    exact h.trans (mul_le_mul_of_nonneg_left (lower x) hA.le)

#print axioms promotion_linear_bound

end Hilbert16.CleanRoom
