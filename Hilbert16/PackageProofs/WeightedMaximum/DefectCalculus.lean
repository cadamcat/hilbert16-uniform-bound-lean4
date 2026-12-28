import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-!
# Differential identities for a holomorphic gauge

The actual anti-Cauchy–Riemann defect obeys a product rule and vanishes
for a holomorphic factor. A continuously differentiable value therefore
has a measurable defect after extension by zero from an open domain.
Source: 03-separation.tex:337–377,823–853.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter MeasureTheory
open scoped Topology

/-- The real-coordinate anti-Cauchy–Riemann defect.
Source: 03-separation.tex:337–377. -/
def valueDefect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1

/-- Local equality preserves the actual derivative defect.
Source: 03-separation.tex:337–377. -/
theorem valueDefect_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    valueDefect f z = valueDefect g z := by
  unfold valueDefect
  rw [h.fderiv_eq]

/-- The actual defect satisfies the product rule.
Source: 03-separation.tex:823–853. -/
theorem valueDefect_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    valueDefect (fun w => f w * g w) z =
      f z * valueDefect g z + g z * valueDefect f z := by
  simp only [valueDefect, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Holomorphic factors have zero anti-Cauchy–Riemann defect.
Source: 03-separation.tex:823–853. -/
theorem valueDefect_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : valueDefect f z = 0 := by
  unfold valueDefect
  simp only [hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  have hI := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
  simpa only [smul_eq_mul, mul_one, sub_eq_zero] using hI

/-- The actual defect is continuous on an open C¹ domain.
Source: 03-separation.tex:337–377. -/
theorem continuousOn_valueDefect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (valueDefect f) U := by
  have hd := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (hd.clm_apply continuousOn_const).sub
    (continuousOn_const.mul (hd.clm_apply continuousOn_const))

/-- The zero-extended actual defect is measurable, without separate data
for source representatives. Source: 03-separation.tex:337–377,833–853. -/
theorem aestronglyMeasurable_indicator_valueDefect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    AEStronglyMeasurable (U.indicator (valueDefect f)) volume := by
  exact (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
    ((continuousOn_valueDefect hU hf).aestronglyMeasurable hU.measurableSet)

end Hilbert16.PackageProofs.WeightedMaximum
