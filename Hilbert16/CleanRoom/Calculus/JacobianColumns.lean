import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.ComplexUnknownJacobian
/-! # Operator bounds from independent real and imaginary partials -/

set_option autoImplicit false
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

/-- Fix one componentwise accuracy before testing the old equations.
It pays the same contraction margin at every member where the old
independent partials satisfy that accuracy.
Source: `04-calculus.tex:825–855,889–906`. -/
theorem unknownJacobian_component_margin {q : ℕ} (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ComplexSpace q →L[ℝ] ComplexSpace q,
      (∀ j, ‖(J.toContinuousLinearMap - D) (Pi.single j (1 : ℂ))‖ ≤ ε) →
      (∀ j, ‖(J.toContinuousLinearMap - D) (Pi.single j Complex.I)‖ ≤ ε) →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp D‖ ≤ (1 / 2 : ℝ) := by
  let K := ‖J.symm.toContinuousLinearMap‖
  let ε := (1 / 2 : ℝ) / ((K + 1) * (2 * q + 1))
  have K_nonneg : 0 ≤ K := norm_nonneg _
  have divisor_pos : 0 < (K + 1) * (2 * (q : ℝ) + 1) := by positivity
  have ε_pos : 0 < ε := div_pos (by norm_num) divisor_pos
  refine ⟨ε, ε_pos, fun D real imaginary => ?_⟩
  have identity : ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp D =
      J.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap - D) := by
    apply ContinuousLinearMap.ext
    intro x
    change x - J.symm (D x) = J.symm (J x - D x)
    simp
  rw [identity]
  calc
    _ ≤ K * ‖J.toContinuousLinearMap - D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * (2 * q * ε) := by
      exact mul_le_mul_of_nonneg_left (unknownJacobian_norm_le_of_columns _ ε_pos.le real imaginary) K_nonneg
    _ ≤ (K + 1) * ((2 * q + 1) * ε) := by
      refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ε_pos.le
    _ = (1 / 2 : ℝ) := by
      unfold ε
      field_simp [show K + 1 ≠ 0 by positivity, show 2 * (q : ℝ) + 1 ≠ 0 by positivity]

#print axioms unknownJacobian_norm_le_of_columns
#print axioms unknownJacobian_component_margin

end Hilbert16.CleanRoom
