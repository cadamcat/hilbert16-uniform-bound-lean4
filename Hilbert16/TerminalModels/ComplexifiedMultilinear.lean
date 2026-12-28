import Mathlib.Analysis.Complex.Basic
import Hilbert16.TerminalModels.MultilinearCoordinates
/-! # Complex coordinate extensions of real multilinear coefficients -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators

variable {n m : ℕ}

def complexifiedMultilinear
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin n → ℂ) ℂ :=
  ∑ k : Fin m → Fin n, Complex.ofReal (coordinateCoefficient p k) • coordinateWord k

theorem complexifiedMultilinear_apply
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ)
    (x : Fin m → Fin n → ℂ) :
    complexifiedMultilinear p x =
      ∑ k : Fin m → Fin n, Complex.ofReal (coordinateCoefficient p k) * ∏ i, x i (k i) := by
  simp [complexifiedMultilinear, smul_eq_mul]

/-- Extending the coefficients does not change their actual values on real
inputs. In particular this retains nonsymmetric multilinear coefficients. -/
theorem complexifiedMultilinear_real
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ)
    (x : Fin m → Fin n → ℝ) :
    complexifiedMultilinear p (fun i j => (x i j : ℂ)) = (p x : ℂ) := by
  calc
    complexifiedMultilinear p (fun i j => (x i j : ℂ)) =
        (coordinateExpansion p (fun _ => 1) x : ℂ) := by
      simp only [complexifiedMultilinear_apply, coordinateExpansion_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one,
        Complex.ofReal_prod, one_mul]
    _ = (p x : ℂ) := by rw [coordinateExpansion_one]

/-- Complex extension costs at most one dimension factor per input slot. -/
theorem complexifiedMultilinear_norm_le
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ) :
    ‖complexifiedMultilinear p‖ ≤ (n : ℝ) ^ m * ‖p‖ := by
  classical
  calc
    ‖complexifiedMultilinear p‖ ≤
        ∑ k : Fin m → Fin n, ‖Complex.ofReal (coordinateCoefficient p k) • coordinateWord k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : Fin m → Fin n, ‖p‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, Complex.norm_real]
      exact (mul_le_mul (coordinateCoefficient_norm_le p k) (coordinateWord_norm_le (𝕜 := ℂ) k)
        (norm_nonneg _) (norm_nonneg p)).trans_eq (mul_one _)
    _ = (n : ℝ) ^ m * ‖p‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

#print axioms complexifiedMultilinear_real
#print axioms complexifiedMultilinear_norm_le

end Hilbert16.TerminalModels
