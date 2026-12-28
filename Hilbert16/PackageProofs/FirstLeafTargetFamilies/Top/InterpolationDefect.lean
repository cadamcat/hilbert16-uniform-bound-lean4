import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstGlue
/-!
# The path defect of a literal interpolation

The product rule separates the two old defects from the new seam source.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

/-- The exact product rule for the real path defect of two smooth pieces. -/
theorem leaf_interpolation_defect (χ f g : ℂ → ℂ) (z : ℂ)
    (hχ : DifferentiableAt ℝ χ z) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun v => (1 - χ v) * f v + χ v * g v) z Complex.I -
        Complex.I * fderiv ℝ (fun v => (1 - χ v) * f v + χ v * g v) z 1 =
      (1 - χ z) * (fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1) +
        χ z * (fderiv ℝ g z Complex.I - Complex.I * fderiv ℝ g z 1) +
        (g z - f z) * (fderiv ℝ χ z Complex.I - Complex.I * fderiv ℝ χ z 1) := by
  have hleft : DifferentiableAt ℝ (fun v => (1 : ℂ) - χ v) z :=
    (differentiableAt_const (1 : ℂ)).sub hχ
  have hA : DifferentiableAt ℝ (fun v => (1 - χ v) * f v) z := hleft.mul hf
  have hB : DifferentiableAt ℝ (fun v => χ v * g v) z := hχ.mul hg
  rw [fderiv_fun_add hA hB, fderiv_fun_mul hleft hf,
    fderiv_fun_mul hχ hg, fderiv_fun_sub (differentiableAt_const (1 : ℂ)) hχ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    fderiv_const_apply, ContinuousLinearMap.zero_apply,
    zero_sub, smul_eq_mul]
  ring

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
