import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
/-!
# Exact defect of the interpolation of two band values

The cutoff defect is multiplied by the difference of the original values.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic (pathDefect pathDefect_congr pathDefect_add pathDefect_mul)
open scoped Topology

/-- Subtracting a cutoff from one negates its actual defect. -/
theorem pathDefect_one_sub (χ : ℂ → ℂ) (z : ℂ) :
    pathDefect (fun w => 1 - χ w) z = -pathDefect χ z := by
  simp only [pathDefect, fderiv_const_sub, neg_apply]
  ring

/-- Differentiation of the actual interpolation retains the cutoff defect
multiplied by the difference of the two local values. -/
theorem pathDefect_interpolation {χ a b : ℂ → ℂ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ z) (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    pathDefect (fun w => (1 - χ w) * a w + χ w * b w) z =
      (1 - χ z) * pathDefect a z + χ z * pathDefect b z + (b z - a z) * pathDefect χ z := by
  have hχ0 : DifferentiableAt ℝ (fun w => 1 - χ w) z := (differentiableAt_const (1 : ℂ)).sub hχ
  rw [pathDefect_add (f := fun w => (1 - χ w) * a w) (g := fun w => χ w * b w)
      (hχ0.mul ha) (hχ.mul hb),
    pathDefect_mul hχ0 ha, pathDefect_mul hχ hb,
    pathDefect_one_sub]
  ring

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
