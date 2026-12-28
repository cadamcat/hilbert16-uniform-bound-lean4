import Hilbert16.PacketCalculus.SourceRequirements
/-! # Exact support budgets for the three product remainder terms -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

/- Source: 04-calculus.tex:291–309.
Write Mf=max 0 M-min 0 Lg+1 and Mg=max 0 M-min 0 Lf+1.
For Rf*Tg the exponent is exactly -max 0 M; the symmetric term
has the same exponent. For Rf*Rg, Mf+Mg>=M since both negative
parts are <=0 and max 0 M>=M. Apply norm_mul, the three supplied
bounds and exp_add, compare exponents using S>=0, then add the
three nonnegative prefactors by the triangle inequality.
-/
/-- The actual deeper factor budgets pay all three remainder products
using the exact support lower bounds.
Source: 04-calculus.tex:291–309. -/
theorem sourceFactorRemainderProducts_bound
    (M Lf Lg S Cf Cg Df Dg : ℝ) (hS : 0 ≤ S)
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg) (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg)
    (Rf Rg Tf Tg : ℂ)
    (hf : ‖Rf‖ ≤ Cf * Real.exp (-(max 0 M - min 0 Lg + 1) * S))
    (hg : ‖Rg‖ ≤ Cg * Real.exp (-(max 0 M - min 0 Lf + 1) * S))
    (htf : ‖Tf‖ ≤ Df * Real.exp ((1 - min 0 Lf) * S))
    (htg : ‖Tg‖ ≤ Dg * Real.exp ((1 - min 0 Lg) * S)) :
    ‖Rf * Tg + Tf * Rg + Rf * Rg‖ ≤
      (Cf * Dg + Df * Cg + Cf * Cg) * Real.exp (-M * S) := by
  let Mf : ℝ := max 0 M - min 0 Lg + 1
  let Mg : ℝ := max 0 M - min 0 Lf + 1
  have hbudget : M ≤ Mf + Mg := by
    dsimp [Mf, Mg]
    nlinarith [le_max_left (0 : ℝ) M, le_max_right (0 : ℝ) M,
      min_le_left (0 : ℝ) Lf, min_le_left (0 : ℝ) Lg]
  have hRfTgExp : -Mf * S + (1 - min 0 Lg) * S ≤ -M * S := by
    calc
      -Mf * S + (1 - min 0 Lg) * S = -max 0 M * S := by dsimp [Mf]; ring
      _ ≤ -M * S := by
        have hM : M ≤ max 0 M := le_max_right (0 : ℝ) M
        have hscale := mul_le_mul_of_nonneg_right hM hS
        nlinarith
  have hTfRgExp : (1 - min 0 Lf) * S + -Mg * S ≤ -M * S := by
    calc
      (1 - min 0 Lf) * S + -Mg * S = -max 0 M * S := by dsimp [Mg]; ring
      _ ≤ -M * S := by
        have hM : M ≤ max 0 M := le_max_right (0 : ℝ) M
        have hscale := mul_le_mul_of_nonneg_right hM hS
        nlinarith
  have hRfRgExp : -Mf * S + -Mg * S ≤ -M * S := by
    calc
      -Mf * S + -Mg * S = -(Mf + Mg) * S := by ring
      _ ≤ -M * S := by
        have hscale := mul_le_mul_of_nonneg_right hbudget hS
        nlinarith
  have hRfTg : ‖Rf * Tg‖ ≤ Cf * Dg * Real.exp (-M * S) := by
    calc
      ‖Rf * Tg‖ = ‖Rf‖ * ‖Tg‖ := norm_mul _ _
      _ ≤ (Cf * Real.exp (-Mf * S)) * (Dg * Real.exp ((1 - min 0 Lg) * S)) :=
        mul_le_mul hf htg (norm_nonneg _) (mul_nonneg hCf (Real.exp_nonneg _))
      _ = Cf * Dg * (Real.exp (-Mf * S) * Real.exp ((1 - min 0 Lg) * S)) := by ring
      _ = Cf * Dg * Real.exp (-Mf * S + (1 - min 0 Lg) * S) := by rw [← Real.exp_add]
      _ ≤ Cf * Dg * Real.exp (-M * S) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRfTgExp) (mul_nonneg hCf hDg)
  have hTfRg : ‖Tf * Rg‖ ≤ Df * Cg * Real.exp (-M * S) := by
    calc
      ‖Tf * Rg‖ = ‖Tf‖ * ‖Rg‖ := norm_mul _ _
      _ ≤ (Df * Real.exp ((1 - min 0 Lf) * S)) * (Cg * Real.exp (-Mg * S)) :=
        mul_le_mul htf hg (norm_nonneg _) (mul_nonneg hDf (Real.exp_nonneg _))
      _ = Df * Cg * (Real.exp ((1 - min 0 Lf) * S) * Real.exp (-Mg * S)) := by ring
      _ = Df * Cg * Real.exp ((1 - min 0 Lf) * S + -Mg * S) := by rw [← Real.exp_add]
      _ ≤ Df * Cg * Real.exp (-M * S) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTfRgExp) (mul_nonneg hDf hCg)
  have hRfRg : ‖Rf * Rg‖ ≤ Cf * Cg * Real.exp (-M * S) := by
    calc
      ‖Rf * Rg‖ = ‖Rf‖ * ‖Rg‖ := norm_mul _ _
      _ ≤ (Cf * Real.exp (-Mf * S)) * (Cg * Real.exp (-Mg * S)) :=
        mul_le_mul hf hg (norm_nonneg _) (mul_nonneg hCf (Real.exp_nonneg _))
      _ = Cf * Cg * (Real.exp (-Mf * S) * Real.exp (-Mg * S)) := by ring
      _ = Cf * Cg * Real.exp (-Mf * S + -Mg * S) := by rw [← Real.exp_add]
      _ ≤ Cf * Cg * Real.exp (-M * S) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRfRgExp) (mul_nonneg hCf hCg)
  calc
    ‖Rf * Tg + Tf * Rg + Rf * Rg‖ ≤ ‖Rf * Tg + Tf * Rg‖ + ‖Rf * Rg‖ := norm_add_le _ _
    _ ≤ (‖Rf * Tg‖ + ‖Tf * Rg‖) + ‖Rf * Rg‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (Cf * Dg * Real.exp (-M * S) + Df * Cg * Real.exp (-M * S)) +
        Cf * Cg * Real.exp (-M * S) := add_le_add (add_le_add hRfTg hTfRg) hRfRg
    _ = (Cf * Dg + Df * Cg + Cf * Cg) * Real.exp (-M * S) := by ring

end Hilbert16.PacketCalculus.SourceAlgebra
