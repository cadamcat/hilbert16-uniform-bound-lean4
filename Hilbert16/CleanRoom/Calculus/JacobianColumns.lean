import Hilbert16.Blueprint.Controls
import Hilbert16.ImplicitRoots.RealBranch
/-! # Operator bounds from independent real and imaginary partials -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

/-- The two independent real columns of every complex unknown control
the full real-linear derivative in the maximum norm.
Source: `04-calculus.tex:223–228,825–855,889–906`. -/
theorem unknownJacobian_norm_le_of_columns {q : ℕ} (L : ComplexSpace q →L[ℝ] ComplexSpace q)
    {ε : ℝ} (nonneg : 0 ≤ ε)
    (re : ∀ j, ‖L (Pi.single j (1 : ℂ))‖ ≤ ε)
    (im : ∀ j, ‖L (Pi.single j Complex.I)‖ ≤ ε) : ‖L‖ ≤ 2 * q * ε := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let realColumn := fun j : Fin q => (x j).re • (Pi.single j (1 : ℂ) : ComplexSpace q)
  let imaginaryColumn := fun j : Fin q => (x j).im • (Pi.single j Complex.I : ComplexSpace q)
  have split : (∑ j, (realColumn j + imaginaryColumn j)) = x := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp [realColumn, imaginaryColumn, Complex.re_add_im]
    · intro j _ h
      simp [realColumn, imaginaryColumn, Pi.single_apply, h, Ne.symm h]
    · simp
  have coordinate (j : Fin q) : |(x j).re| ≤ ‖x‖ ∧ |(x j).im| ≤ ‖x‖ :=
    ⟨(Complex.abs_re_le_norm _).trans (norm_le_pi_norm x j),
      (Complex.abs_im_le_norm _).trans (norm_le_pi_norm x j)⟩
  have bound (j : Fin q) : ‖L (realColumn j + imaginaryColumn j)‖ ≤ 2 * (ε * ‖x‖) := by
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have r : ‖L (realColumn j)‖ ≤ ‖x‖ * ε := by
      rw [show realColumn j = (x j).re • Pi.single j (1 : ℂ) from rfl, map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (coordinate j).1 (re j) (norm_nonneg _) (norm_nonneg _)
    have i : ‖L (imaginaryColumn j)‖ ≤ ‖x‖ * ε := by
      rw [show imaginaryColumn j = (x j).im • Pi.single j Complex.I from rfl, map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (coordinate j).2 (im j) (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ ‖x‖ * ε + ‖x‖ * ε := add_le_add r i
      _ = 2 * (ε * ‖x‖) := by ring
  conv_lhs => rw [← split, map_sum]
  calc
    ‖∑ j, L (realColumn j + imaginaryColumn j)‖ ≤ ∑ j, ‖L (realColumn j + imaginaryColumn j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin q, 2 * (ε * ‖x‖) := Finset.sum_le_sum fun j _ => bound j
    _ = 2 * q * ε * ‖x‖ := by simp; ring

end Hilbert16.CleanRoom
