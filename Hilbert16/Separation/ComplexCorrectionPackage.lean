import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Correction
import Hilbert16.Separation.Maximum
/-!
The holomorphic correction for the anti-Cauchy–Riemann defect
`∂y f - I ∂x f`, with the area-transform normalization of §3,
lines 337–377.
-/

open Set MeasureTheory

namespace Hilbert16.Separation

/-- The area Cauchy transform commutes with constant complex multiplication. -/
theorem areaCauchyTransform_const_mul (c : ℂ) (a : ℂ → ℂ) (z : ℂ) :
    areaCauchyTransform (fun w => c * a w) z = c * areaCauchyTransform a z := by
  unfold areaCauchyTransform
  simp_rw [mul_div_assoc, integral_const_mul]
  exact (mul_smul_comm (Real.pi⁻¹ : ℝ) c _).symm

end Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

/-- Correcting the actual antiholomorphic defect produces a holomorphic
function, including for sources with jumps outside the working domain. -/
theorem holomorphic_cauchy_correction_proof (U : Set ℂ) (hU : IsOpen U)
    (f a : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (ha : Integrable a) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z, ‖a z‖ ≤ M)
    (hdefect : ∀ z ∈ U,
      fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = a z) :
    DifferentiableOn ℂ
      (fun z => f z - (Complex.I / 2) * Separation.areaCauchyTransform a z) U := by
  let s : ℂ → ℂ := fun z => (Complex.I / 2) * a z
  have hs : Integrable s := ha.const_mul (Complex.I / 2)
  have hsbound : ∀ᵐ z, ‖s z‖ ≤ ‖(Complex.I / 2 : ℂ)‖ * M := by
    filter_upwards [hbound] with z hz
    simpa only [s, norm_mul] using
      mul_le_mul_of_nonneg_left hz (norm_nonneg (Complex.I / 2 : ℂ))
  have hsource : ∀ z ∈ U,
      Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I =
        2 * Complex.I * s z := by
    intro z hz
    calc
      _ = -a z := by linear_combination -(hdefect z hz)
      _ = 2 * Complex.I * s z := by dsimp [s]; ring_nf; simp
  have hcorrected := Separation.differentiableOn_sub_areaCauchyTransform hU
    hf.continuousOn (fun z hz =>
      hf.differentiableOn_one.hasFDerivAt (hU.mem_nhds hz))
    hs (mul_nonneg (norm_nonneg _) hM) hsbound hsource
  simpa only [s, Separation.areaCauchyTransform_const_mul] using hcorrected

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof
