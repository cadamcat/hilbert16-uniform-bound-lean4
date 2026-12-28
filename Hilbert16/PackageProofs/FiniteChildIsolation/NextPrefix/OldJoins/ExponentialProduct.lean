import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.ContourInputs
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ExponentialDifference
/-!
# Multiplication of a retained join error by one later exponential

A small real part of the later rate and its exponentially small difference
across the join preserve a positive part of the original precision.
Source: 03-separation.tex:289–294,1104–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Hilbert16.Blueprint
open Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate

theorem normalized_error_bound {X Y U W : ℂ} {K C β δ J L a : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hβ : 0 < β) (hδ : 0 ≤ δ) (hJ : 0 ≤ J)
    (hsmall : (L + 2 * |a|) * δ ≤ β / 4) (hL : 0 ≤ L)
    (hXY : ‖X - Y‖ ≤ K * Real.exp (-β * J))
    (hY : ‖Y‖ ≤ Real.exp (L * δ * J))
    (hU : |U.re| ≤ δ * J) (hW : |W.re| ≤ 2 * δ * J)
    (hdiff : ‖U - W‖ ≤ C * Real.exp (-β / 2 * J)) :
    ‖X * Complex.exp ((a : ℂ) * U) - Y * Complex.exp ((a : ℂ) * W)‖ ≤
      (K + |a| * C) * Real.exp (-β / 4 * J) := by
  have haδ : |a| * δ ≤ β / 4 := by
    nlinarith [mul_nonneg hL hδ, mul_nonneg (abs_nonneg a) hδ]
  have hre (Z : ℂ) (hZ : |Z.re| ≤ 2 * δ * J) :
      ((a : ℂ) * Z).re ≤ 2 * |a| * δ * J := by
    rw [Complex.re_ofReal_mul]
    calc
      a * Z.re ≤ |a * Z.re| := le_abs_self _
      _ = |a| * |Z.re| := abs_mul _ _
      _ ≤ |a| * (2 * δ * J) := mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
      _ = _ := by ring
  have hU' : |U.re| ≤ 2 * δ * J := by nlinarith [mul_nonneg hδ hJ]
  have hfac : ‖Complex.exp ((a : ℂ) * U)‖ ≤ Real.exp (|a| * δ * J) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    apply Real.exp_le_exp.mpr
    calc
      a * U.re ≤ |a * U.re| := le_abs_self _
      _ = |a| * |U.re| := abs_mul _ _
      _ ≤ |a| * (δ * J) := mul_le_mul_of_nonneg_left hU (abs_nonneg _)
      _ = _ := by ring
  have hscalar : ‖(a : ℂ) * U - (a : ℂ) * W‖ ≤
      |a| * (C * Real.exp (-β / 2 * J)) := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  have hfacdiff : ‖Complex.exp ((a : ℂ) * U) - Complex.exp ((a : ℂ) * W)‖ ≤
      Real.exp (2 * |a| * δ * J) * (|a| * (C * Real.exp (-β / 2 * J))) :=
    (norm_exp_sub_exp_le_of_re_le (hre U hU') (hre W hW)).trans
      (mul_le_mul_of_nonneg_left hscalar (Real.exp_pos _).le)
  have ht₁ : ‖X - Y‖ * ‖Complex.exp ((a : ℂ) * U)‖ ≤
      K * Real.exp (-β / 4 * J) := by
    calc
      _ ≤ (K * Real.exp (-β * J)) * Real.exp (|a| * δ * J) :=
        mul_le_mul hXY hfac (norm_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)
      _ = K * Real.exp ((-β + |a| * δ) * J) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : -β + |a| * δ ≤ -β / 4) hJ)) hK
  have ht₂ : ‖Y‖ * ‖Complex.exp ((a : ℂ) * U) - Complex.exp ((a : ℂ) * W)‖ ≤
      |a| * C * Real.exp (-β / 4 * J) := by
    calc
      _ ≤ Real.exp (L * δ * J) *
          (Real.exp (2 * |a| * δ * J) * (|a| * (C * Real.exp (-β / 2 * J)))) :=
        mul_le_mul hY hfacdiff (norm_nonneg _) (Real.exp_nonneg _)
      _ = |a| * C * Real.exp (((L + 2 * |a|) * δ - β / 2) * J) := by
        rw [show ((L + 2 * |a|) * δ - β / 2) * J =
          L * δ * J + (2 * |a| * δ * J + (-β / 2 * J)) by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : (L + 2 * |a|) * δ - β / 2 ≤ -β / 4) hJ))
        (mul_nonneg (abs_nonneg _) hC)
  have heq : X * Complex.exp ((a : ℂ) * U) - Y * Complex.exp ((a : ℂ) * W) =
      (X - Y) * Complex.exp ((a : ℂ) * U) +
        Y * (Complex.exp ((a : ℂ) * U) - Complex.exp ((a : ℂ) * W)) := by ring
  rw [heq]
  calc
    _ ≤ ‖(X - Y) * Complex.exp ((a : ℂ) * U)‖ +
        ‖Y * (Complex.exp ((a : ℂ) * U) - Complex.exp ((a : ℂ) * W))‖ := norm_add_le _ _
    _ = ‖X - Y‖ * ‖Complex.exp ((a : ℂ) * U)‖ +
        ‖Y‖ * ‖Complex.exp ((a : ℂ) * U) - Complex.exp ((a : ℂ) * W)‖ := by simp only [norm_mul]
    _ ≤ K * Real.exp (-β / 4 * J) + |a| * C * Real.exp (-β / 4 * J) := add_le_add ht₁ ht₂
    _ = _ := by ring

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
