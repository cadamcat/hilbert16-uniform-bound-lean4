import Mathlib.MeasureTheory.Integral.Prod
import Hilbert16.Separation.Cauchy
/-!
Absolute integrability and Fubini interchange for the area Cauchy transform
along a measurable parameterization with an integrable weight. The curve may
meet the support of the source. This supplies the interchange needed for the
Cauchy–Green correction in 03-separation.tex:349–362.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Separation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The weighted Cauchy kernel is jointly absolutely integrable. No separation
between the parameterized curve and the support of the source is required. -/
theorem integrable_weighted_cauchyKernel {a : ℂ → ℂ} {A : ℝ}
    {γ b : α → ℂ} (hA : 0 ≤ A) (ha : Integrable a)
    (hbound : ∀ᵐ w, ‖a w‖ ≤ A) (hγ : Measurable γ) (hb : Integrable b μ) :
    Integrable (fun p : α × ℂ => b p.1 * (a p.2 / (γ p.1 - p.2)))
      (μ.prod volume) := by
  obtain ⟨C, hC, hkernel⟩ := exists_cauchyKernel_integral_bound
  let B : ℝ := C * (A + ∫ w : ℂ, ‖a w‖)
  have hmeas : AEStronglyMeasurable
      (fun p : α × ℂ => b p.1 * (a p.2 / (γ p.1 - p.2))) (μ.prod volume) :=
    hb.aestronglyMeasurable.comp_fst.mul
      (ha.aestronglyMeasurable.comp_snd.div₀
        ((hγ.comp measurable_fst).sub measurable_snd).aestronglyMeasurable)
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · exact Eventually.of_forall fun t => (hkernel a A hA ha hbound (γ t)).1.const_mul (b t)
  · apply (hb.norm.mul_const B).mono' hmeas.norm.integral_prod_right'
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp_rw [norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hkernel a A hA ha hbound (γ t)).2 (norm_nonneg _)

/-- Integration of the area Cauchy transform along a weighted parameterization
equals the area integral of the corresponding inverse-kernel integral. -/
theorem integral_areaCauchyTransform [SFinite μ] {a : ℂ → ℂ} {A : ℝ} {γ b : α → ℂ}
    (hA : 0 ≤ A) (ha : Integrable a) (hbound : ∀ᵐ w, ‖a w‖ ≤ A)
    (hγ : Measurable γ) (hb : Integrable b μ) :
    (∫ t, b t * areaCauchyTransform a (γ t) ∂μ) =
      (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, a w * (∫ t, b t / (γ t - w) ∂μ) := by
  have hjoint := integrable_weighted_cauchyKernel hA ha hbound hγ hb
  calc
    (∫ t, b t * areaCauchyTransform a (γ t) ∂μ) =
        (Real.pi⁻¹ : ℝ) • ∫ t, (∫ w : ℂ, b t * (a w / (γ t - w))) ∂μ := by
      simp only [areaCauchyTransform, integral_const_mul, integral_smul, mul_smul_comm]
    _ = (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, ∫ t, b t * (a w / (γ t - w)) ∂μ := by
      rw [integral_integral_swap hjoint]
    _ = (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, a w * (∫ t, b t / (γ t - w) ∂μ) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        change (∫ t, b t * (a w / (γ t - w)) ∂μ) =
          a w * (∫ t, b t / (γ t - w) ∂μ)
        rw [← integral_const_mul]
        congr 1
        funext t
        ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.integrable_weighted_cauchyKernel
#print axioms Hilbert16.Separation.integral_areaCauchyTransform
