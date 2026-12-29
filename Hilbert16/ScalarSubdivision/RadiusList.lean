import Mathlib.Data.Finset.Prod
import Hilbert16.ScalarSubdivision.PoleGeometry
/-! # The complete pole and numerator-balance radius list -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def balanceExponent {N : ℕ} (lr : Fin (N + 1) × Fin (N + 1)) : ℚ :=
  1 / ((lr.2.val : ℚ) - (lr.1.val : ℚ))

def balanceRadius {N : ℕ} (coefficient : Fin (N + 1) → ℝ)
    (lr : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  Real.rpow |coefficient lr.1 / coefficient lr.2| (balanceExponent lr : ℝ)

theorem balanceRadius_pow {N : ℕ} (coefficient : Fin (N + 1) → ℝ)
    (l r : Fin (N + 1)) (hlr : l < r) :
    balanceRadius coefficient (l, r) ^ (r.val - l.val) = |coefficient l / coefficient r| := by
  have he : (balanceExponent (l, r) : ℝ) = ((r.val - l.val : ℕ) : ℝ)⁻¹ := by
    simp only [balanceExponent, one_div, Rat.cast_inv, Rat.cast_sub,
      Rat.cast_natCast, Nat.cast_sub (Nat.le_of_lt hlr)]
  unfold balanceRadius
  rw [he]
  exact Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.ne_of_gt (Nat.sub_pos_of_lt hlr))

end Hilbert16.ScalarSubdivision
