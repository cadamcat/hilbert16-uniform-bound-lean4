import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-!
The area Cauchy transform and its uniform norm estimate. Splitting the kernel at
unit distance gives the estimate used in §3, the holomorphic proxy and weighted
maximum arguments (03-separation.tex:337–360, 823–853).
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace Hilbert16.Separation

/-- The area Cauchy transform of a source extended to the complex plane. -/
noncomputable def areaCauchyTransform (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, a w / (z - w)

private noncomputable def nearCauchyKernel (w : ℂ) : ℝ :=
  (ball (0 : ℂ) 1).indicator (fun w : ℂ => ‖w‖⁻¹) w

private theorem nearCauchyKernel_nonneg (w : ℂ) : 0 ≤ nearCauchyKernel w := by
  exact indicator_nonneg (fun w _ => inv_nonneg.mpr (norm_nonneg w)) w

/-- The planar inverse-distance kernel is integrable on every bounded disk. -/
theorem integrableOn_inv_norm_ball (r : ℝ) :
    IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball (0 : ℂ) r) := by
  apply integrableOn_ball_of_norm_le_rpow
    (by norm_num [Complex.finrank_real_complex] : 1 ≤ Module.finrank ℝ ℂ)
    (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex] : (1 : ℝ) < Module.finrank ℝ ℂ)
  · exact Eventually.of_forall fun w => by
      simp only [Real.norm_eq_abs, abs_inv, abs_norm, one_mul, Real.rpow_neg_one]
      exact le_rfl
  · exact (measurable_norm.inv).aestronglyMeasurable

private theorem integrable_nearCauchyKernel : Integrable nearCauchyKernel :=
  (integrableOn_inv_norm_ball 1).integrable_indicator measurableSet_ball

/-- The absolute Cauchy kernel integral has a uniform L-infinity/L1 bound,
including at evaluation points in the support of the source. -/
theorem exists_cauchyKernel_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ → ℂ) (A : ℝ), 0 ≤ A → Integrable a →
      (∀ᵐ w, ‖a w‖ ≤ A) → ∀ z : ℂ,
        Integrable (fun w : ℂ => a w / (z - w)) ∧
        (∫ w : ℂ, ‖a w / (z - w)‖) ≤ C * (A + ∫ w : ℂ, ‖a w‖) := by
  let K : ℝ := ∫ w : ℂ, nearCauchyKernel w
  have hK : 0 ≤ K := integral_nonneg nearCauchyKernel_nonneg
  refine ⟨K + 1, by linarith, ?_⟩
  intro a A hA ha hbound z
  let k : ℂ → ℝ := fun w => nearCauchyKernel (w - z)
  have hk : Integrable k := integrable_nearCauchyKernel.comp_sub_right z
  have hik : (∫ w : ℂ, k w) = K := integral_sub_right_eq_self nearCauchyKernel z
  let b : ℂ → ℝ := fun w => A * k w + ‖a w‖
  have hb : Integrable b := (hk.const_mul A).add ha.norm
  have hdom : ∀ᵐ w, ‖a w / (z - w)‖ ≤ b w := by
    filter_upwards [hbound] with w hw
    rw [norm_div, div_eq_mul_inv]
    by_cases hnear : ‖z - w‖ < 1
    · have hkw : k w = ‖z - w‖⁻¹ := by
        have hmem : w - z ∈ ball (0 : ℂ) 1 := by
          simpa only [mem_ball, dist_zero_right, norm_sub_rev] using hnear
        change (ball (0 : ℂ) 1).indicator (fun v : ℂ => ‖v‖⁻¹) (w - z) = _
        rw [indicator_of_mem hmem, norm_sub_rev]
      calc
        ‖a w‖ * ‖z - w‖⁻¹ ≤ A * k w := by
          rw [hkw]
          exact mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ b w := le_add_of_nonneg_right (norm_nonneg _)
    · have hkw : k w = 0 := by
        have hnot : w - z ∉ ball (0 : ℂ) 1 := by
          simpa only [mem_ball, dist_zero_right, norm_sub_rev] using hnear
        exact indicator_of_notMem hnot _
      have hinv : ‖z - w‖⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (le_of_not_gt hnear)
      calc
        ‖a w‖ * ‖z - w‖⁻¹ ≤ ‖a w‖ * 1 :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = b w := by simp [b, hkw]
  have hmeas : AEStronglyMeasurable (fun w : ℂ => a w / (z - w)) volume :=
    ha.aestronglyMeasurable.div₀ (by fun_prop)
  have hint : Integrable (fun w : ℂ => a w / (z - w)) := hb.mono' hmeas hdom
  refine ⟨hint, ?_⟩
  have hbint : (∫ w : ℂ, b w) = A * K + ∫ w : ℂ, ‖a w‖ := by
    rw [integral_add (hk.const_mul A) ha.norm, integral_const_mul, hik]
  have hraw : (∫ w : ℂ, ‖a w / (z - w)‖) ≤ A * K + ∫ w : ℂ, ‖a w‖ := by
    calc
      (∫ w : ℂ, ‖a w / (z - w)‖) ≤ ∫ w : ℂ, b w :=
        integral_mono_ae hint.norm hb hdom
      _ = A * K + ∫ w : ℂ, ‖a w‖ := hbint
  have haint : 0 ≤ ∫ w : ℂ, ‖a w‖ := integral_nonneg (fun _ => norm_nonneg _)
  nlinarith [mul_nonneg hK haint]

/-- The area Cauchy transform of any integrable, essentially bounded source is
uniformly bounded by a universal constant times the sum of its L-infinity bound
and its L1 norm. The area integral is absolutely integrable at every evaluation
point, including points in the support of the source. -/
theorem exists_areaCauchyTransform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ → ℂ) (A : ℝ), 0 ≤ A → Integrable a →
      (∀ᵐ w, ‖a w‖ ≤ A) → ∀ z : ℂ,
        Integrable (fun w : ℂ => a w / (z - w)) ∧
        ‖areaCauchyTransform a z‖ ≤ C * (A + ∫ w : ℂ, ‖a w‖) := by
  obtain ⟨C, hC, hkernel⟩ := exists_cauchyKernel_integral_bound
  refine ⟨C / Real.pi, div_pos hC Real.pi_pos, ?_⟩
  intro a A hA ha hbound z
  obtain ⟨hint, hraw⟩ := hkernel a A hA ha hbound z
  refine ⟨hint, ?_⟩
  calc
    ‖areaCauchyTransform a z‖ = Real.pi⁻¹ * ‖∫ w : ℂ, a w / (z - w)‖ := by
      rw [areaCauchyTransform, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr Real.pi_pos)]
    _ ≤ Real.pi⁻¹ * (C * (A + ∫ w : ℂ, ‖a w‖)) :=
      mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans hraw) (inv_nonneg.mpr Real.pi_pos.le)
    _ = C / Real.pi * (A + ∫ w : ℂ, ‖a w‖) := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_cauchyKernel_integral_bound
#print axioms Hilbert16.Separation.exists_areaCauchyTransform_bound
