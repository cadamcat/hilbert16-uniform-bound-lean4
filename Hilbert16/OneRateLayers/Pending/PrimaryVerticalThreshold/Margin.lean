import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# Numerical floors for a primary vertical derivative

A logarithm floor beats a fixed background bound, and a gap floor makes the
later coefficient mass smaller than half the reciprocal of `e`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- Logarithm floor that makes the leading exponential `2 e` times a fixed bound. -/
def primaryLogFloor (Bnd c : ℝ) : ℝ :=
  Real.log (8 * Bnd / (3 * c)) + 1 / 4 + 1

/-- Gap floor that absorbs a fixed later coefficient mass. -/
def primaryGapFloor (M c : ℝ) : ℝ :=
  Real.log (4 * M / c + 1) + 1 / 2 + 1

/-- The leading exponential at the logarithm floor is `2 e` times the background bound. -/
theorem primary_floor_identity (Bnd c L₀ : ℝ) (hB : 0 < Bnd) (hc : 0 < c)
    (hL₀ : L₀ = primaryLogFloor Bnd c) :
    c * Real.exp (L₀ - 1 / 4) * (3 / 4) = 2 * Real.exp 1 * Bnd := by
  subst hL₀
  unfold primaryLogFloor
  have harg : 0 < 8 * Bnd / (3 * c) := by positivity
  have hL : Real.log (8 * Bnd / (3 * c)) + 1 / 4 + 1 - 1 / 4 =
      Real.log (8 * Bnd / (3 * c)) + 1 := by ring
  rw [hL, Real.exp_add, Real.exp_log harg]
  field_simp
  ring

/-- Later mass at the gap floor is at most `e⁻¹ / 2`. -/
theorem primary_gap_factor (c M G : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hG : G = primaryGapFloor M c) :
    (2 / c) * Real.exp (-G + 1 / 2) * M ≤ Real.exp (-1) / 2 := by
  subst hG
  unfold primaryGapFloor
  set arg : ℝ := 4 * M / c + 1
  have harg : 0 < arg := by
    have hdiv : 0 ≤ 4 * M / c := div_nonneg (by linarith) hc.le
    have : (0 : ℝ) < 1 := by norm_num
    linarith
  have hexp : Real.exp (-(Real.log arg + 1 / 2 + 1) + 1 / 2) = Real.exp (-1) / arg := by
    have hG : -(Real.log arg + 1 / 2 + 1) + 1 / 2 = -Real.log arg + -1 := by
      ring
    rw [hG, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log harg]
    ring
  have hden : 0 < 4 * M + c := by linarith
  have hEq : (2 / c) * Real.exp (-(Real.log arg + 1 / 2 + 1) + 1 / 2) * M =
      2 * M * Real.exp (-1) / (4 * M + c) := by
    rw [hexp]
    have hargEq : c * arg = 4 * M + c := by
      simp only [arg]
      field_simp
    calc (2 / c) * (Real.exp (-1) / arg) * M
        = 2 * M * Real.exp (-1) / (c * arg) := by field_simp
      _ = 2 * M * Real.exp (-1) / (4 * M + c) := by rw [hargEq]
  rw [hEq, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hmul : 4 * M * Real.exp (-1) ≤ Real.exp (-1) * (4 * M + c) := by
    calc 4 * M * Real.exp (-1)
        = Real.exp (-1) * (4 * M) := by ring
      _ ≤ Real.exp (-1) * (4 * M + c) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  linarith

/-- A gap at least `G` makes the later mass at most `e⁻¹ / 2` of the leading lower bound. -/
theorem later_scaled_le (c M refσ Gfloor err Λ leadLower : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (herr0 : 0 ≤ err) (herr : err ≤ 1 / 4) (hΛ : 0 < Λ)
    (hG : Gfloor = primaryGapFloor M c)
    (hlead : leadLower = c * Real.exp (refσ - err) * (1 - err) * Λ) :
    M * Real.exp (refσ - Gfloor + err) * (1 + 2 * err) * Λ ≤
      (Real.exp (-1) / 2) * leadLower := by
  have hden : 0 < 1 - err := by linarith
  have hratio : (1 + 2 * err) / (1 - err) ≤ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hexp : Real.exp (-Gfloor + 2 * err) ≤ Real.exp (-Gfloor + 1 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfactor := primary_gap_factor c M Gfloor hc hM hG
  have hrewrite : M * Real.exp (refσ - Gfloor + err) * (1 + 2 * err) * Λ =
      (M / c) * Real.exp (-Gfloor + 2 * err) * ((1 + 2 * err) / (1 - err)) * leadLower := by
    have hexp_split : Real.exp (refσ - Gfloor + err) =
        Real.exp (-Gfloor + 2 * err) * Real.exp (refσ - err) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hlead, hexp_split]
    field_simp
  have hstep : (M / c) * Real.exp (-Gfloor + 2 * err) * ((1 + 2 * err) / (1 - err)) *
      leadLower ≤ (2 / c) * Real.exp (-Gfloor + 1 / 2) * M * leadLower := by
    have hA : 0 ≤ (M / c) * leadLower := by
      rw [hlead]
      positivity
    have hmul : Real.exp (-Gfloor + 2 * err) * ((1 + 2 * err) / (1 - err)) ≤
        Real.exp (-Gfloor + 1 / 2) * 2 :=
      mul_le_mul hexp hratio (div_nonneg (by linarith) hden.le) (Real.exp_pos _).le
    calc (M / c) * Real.exp (-Gfloor + 2 * err) * ((1 + 2 * err) / (1 - err)) * leadLower
        = ((M / c) * leadLower) *
            (Real.exp (-Gfloor + 2 * err) * ((1 + 2 * err) / (1 - err))) := by ring
      _ ≤ ((M / c) * leadLower) * (Real.exp (-Gfloor + 1 / 2) * 2) :=
          mul_le_mul_of_nonneg_left hmul hA
      _ = (2 / c) * Real.exp (-Gfloor + 1 / 2) * M * leadLower := by ring
  have hhalf : (2 / c) * Real.exp (-Gfloor + 1 / 2) * M * leadLower ≤
      (Real.exp (-1) / 2) * leadLower := by
    have hL : 0 ≤ leadLower := by
      rw [hlead]
      positivity
    calc (2 / c) * Real.exp (-Gfloor + 1 / 2) * M * leadLower
        = ((2 / c) * Real.exp (-Gfloor + 1 / 2) * M) * leadLower := by ring
      _ ≤ (Real.exp (-1) / 2) * leadLower :=
          mul_le_mul_of_nonneg_right hfactor hL
  linarith

/-- The margin left after removing the later terms and the background is positive. -/
theorem primary_margin_pos (Bnd : ℝ) (hB : 0 < Bnd) :
    0 < 2 * Real.exp 1 * Bnd * (1 - Real.exp (-1) / 2) - Bnd := by
  have hE : 1 < Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hhalf : Real.exp 1 * (Real.exp (-1) / 2) = 1 / 2 := by
    calc Real.exp 1 * (Real.exp (-1) / 2)
        = (Real.exp 1 * Real.exp (-1)) / 2 := by ring
      _ = 1 / 2 := by rw [hcancel]
  have hcoef : 2 * Real.exp 1 * (1 - Real.exp (-1) / 2) - 1 =
      2 * (Real.exp 1 - 1) := by
    calc 2 * Real.exp 1 * (1 - Real.exp (-1) / 2) - 1
        = 2 * Real.exp 1 - 2 * (Real.exp 1 * (Real.exp (-1) / 2)) - 1 := by ring
      _ = 2 * Real.exp 1 - 2 * (1 / 2) - 1 := by rw [hhalf]
      _ = 2 * (Real.exp 1 - 1) := by ring
  have hpos : 0 < 2 * (Real.exp 1 - 1) := by linarith
  calc 2 * Real.exp 1 * Bnd * (1 - Real.exp (-1) / 2) - Bnd
      = Bnd * (2 * Real.exp 1 * (1 - Real.exp (-1) / 2) - 1) := by ring
    _ = Bnd * (2 * (Real.exp 1 - 1)) := by rw [hcoef]
    _ > 0 := mul_pos hB hpos

end Hilbert16.OneRateLayers
