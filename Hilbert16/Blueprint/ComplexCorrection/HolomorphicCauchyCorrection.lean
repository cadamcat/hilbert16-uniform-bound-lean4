import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.Separation.Maximum

/-!
# `holomorphic_cauchy_correction`

One declaration of `Hilbert16.Blueprint.ComplexCorrection`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Set MeasureTheory

/-- Correct an actual continuously differentiable function by the area Cauchy
transform of its anti-Cauchy–Riemann defect. With the convention
`A f = ∂y f - I ∂x f`, one has `∂bar f = I A f / 2`.
The source may have jumps outside the open working domain.
Source: 03-separation.tex:337–377. -/
theorem holomorphic_cauchy_correction (U : Set ℂ) (hU : IsOpen U)
    (f a : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (ha : Integrable a) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z, ‖a z‖ ≤ M)
    (hdefect : ∀ z ∈ U,
      fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = a z) :
    DifferentiableOn ℂ
      (fun z => f z - (Complex.I / 2) * Separation.areaCauchyTransform a z) U := by apply @_root_.Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof <;> assumption
