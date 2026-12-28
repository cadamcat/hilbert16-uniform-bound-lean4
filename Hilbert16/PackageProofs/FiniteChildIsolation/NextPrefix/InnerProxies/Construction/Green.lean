import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Interchange
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RectangleKernel
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Green

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

open Complex

/-- ae re ne. -/
theorem ae_re_ne (r : ℝ) : ∀ᵐ w : ℂ, w.re ≠ r := by
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ r :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae (volume.ae_ne r)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

end

section

open Complex

/-- ae im ne. -/
theorem ae_im_ne (r : ℝ) : ∀ᵐ w : ℂ, w.im ≠ r := by
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ r :=
    (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae (volume.ae_ne r)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

end

section

open Complex

/-- rectangle kernel ae. -/
theorem rectangle_kernel_ae {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (fun w : ℂ => rectangleBoundaryIntegral (fun z => (z - w)⁻¹) a b c d) =ᵐ[volume]
      (Ioo a b ×ℂ Ioo c d).indicator (fun _ => (2 : ℂ) * Real.pi * I) := by
  filter_upwards [ae_re_ne a, ae_re_ne b, ae_im_ne c, ae_im_ne d]
    with w hwa hwb hwc hwd
  by_cases hw : w ∈ Ioo a b ×ℂ Ioo c d
  · rw [indicator_of_mem hw]
    exact rectangleBoundaryIntegral_sub_inv_of_mem hw.1.1 hw.1.2 hw.2.1 hw.2.2
  · rw [indicator_of_notMem hw]
    apply rectangleBoundaryIntegral_sub_inv_of_notMem
    intro hclosed
    apply hw
    rw [uIcc_of_le hab, uIcc_of_le hcd] at hclosed
    exact ⟨⟨lt_of_le_of_ne hclosed.1.1 hwa.symm, lt_of_le_of_ne hclosed.1.2 hwb⟩,
      ⟨lt_of_le_of_ne hclosed.2.1 hwc.symm, lt_of_le_of_ne hclosed.2.2 hwd⟩⟩

end

section

open Complex

/-- Oriented interval integration commutes with the area Cauchy transform. -/
theorem intervalIntegral_areaCauchyTransform {source : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hs : Integrable source) (hbound : ∀ᵐ w, ‖source w‖ ≤ A)
    {γ : ℝ → ℂ} (hγ : Measurable γ) (m n : ℝ) :
    (∫ t in m..n, areaCauchyTransform source (γ t)) =
      (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, source w * (∫ t in m..n, (γ t - w)⁻¹) := by
  have hb : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (uIoc m n)) :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume m n).def'
  have hjoint := integrable_weighted_cauchyKernel hA hs hbound hγ hb
  simp only [one_mul] at hjoint
  calc
    (∫ t in m..n, areaCauchyTransform source (γ t)) =
        (Real.pi⁻¹ : ℝ) • ∫ t in m..n, ∫ w : ℂ, source w / (γ t - w) := by
      simp only [areaCauchyTransform, intervalIntegral.integral_smul]
    _ = (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, ∫ t in m..n, source w / (γ t - w) := by
      rw [intervalIntegral_integral_swap hjoint]
    _ = (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, source w * (∫ t in m..n, (γ t - w)⁻¹) := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]

end

section

open Complex

/-- integrable interval cauchyKernel. -/
theorem integrable_interval_cauchyKernel {source : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hs : Integrable source) (hbound : ∀ᵐ w, ‖source w‖ ≤ A)
    {γ : ℝ → ℂ} (hγ : Measurable γ) {m n : ℝ} (hmn : m ≤ n) :
    Integrable (fun w : ℂ => source w * (∫ t in m..n, (γ t - w)⁻¹)) := by
  have hb : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (uIoc m n)) :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume m n).def'
  have hjoint := integrable_weighted_cauchyKernel hA hs hbound hγ hb
  simp only [one_mul] at hjoint
  have hint : Integrable (fun w : ℂ => ∫ t in m..n, source w / (γ t - w)) := by
    simpa only [intervalIntegral.integral_of_le hmn, uIoc_of_le hmn]
      using hjoint.integral_prod_right
  simpa only [div_eq_mul_inv, intervalIntegral.integral_const_mul] using hint

end

section

open Complex

/-- rectangle area interchange. -/
theorem rectangle_area_interchange {source : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hs : Integrable source) (hbound : ∀ᵐ w, ‖source w‖ ≤ A)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rectangleBoundaryIntegral (areaCauchyTransform source) a b c d =
      (Real.pi⁻¹ : ℝ) • ∫ w : ℂ, source w *
        rectangleBoundaryIntegral (fun z => (z - w)⁻¹) a b c d := by
  let E (γ : ℝ → ℂ) (m n : ℝ) (w : ℂ) : ℂ :=
    source w * (∫ t in m..n, (γ t - w)⁻¹)
  let e₀ := E (fun x => x + c * I) a b
  let e₁ := E (fun x => x + d * I) a b
  let e₂ := E (fun y => b + y * I) c d
  let e₃ := E (fun y => a + y * I) c d
  have h₀ : Integrable e₀ := integrable_interval_cauchyKernel hA hs hbound (by fun_prop) hab
  have h₁ : Integrable e₁ := integrable_interval_cauchyKernel hA hs hbound (by fun_prop) hab
  have h₂ : Integrable e₂ := integrable_interval_cauchyKernel hA hs hbound (by fun_prop) hcd
  have h₃ : Integrable e₃ := integrable_interval_cauchyKernel hA hs hbound (by fun_prop) hcd
  have hsum : (∫ w, e₀ w) - (∫ w, e₁ w) + I * (∫ w, e₂ w) - I * (∫ w, e₃ w) =
      ∫ w : ℂ, source w * rectangleBoundaryIntegral (fun z => (z - w)⁻¹) a b c d := by
    rw [← integral_const_mul I, ← integral_const_mul I, ← integral_sub h₀ h₁,
      ← integral_add (f := fun w => e₀ w - e₁ w) (g := fun w => I * e₂ w)
        (h₀.sub h₁) (h₂.const_mul I),
      ← integral_sub (f := fun w => e₀ w - e₁ w + I * e₂ w) (g := fun w => I * e₃ w)
        ((h₀.sub h₁).add (h₂.const_mul I)) (h₃.const_mul I)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      dsimp [e₀, e₁, e₂, e₃, E, rectangleBoundaryIntegral]
      ring
  unfold rectangleBoundaryIntegral
  rw [intervalIntegral_areaCauchyTransform hA hs hbound (by fun_prop),
    intervalIntegral_areaCauchyTransform hA hs hbound (by fun_prop),
    intervalIntegral_areaCauchyTransform hA hs hbound (by fun_prop),
    intervalIntegral_areaCauchyTransform hA hs hbound (by fun_prop)]
  change (Real.pi⁻¹ : ℝ) • (∫ w, e₀ w) - (Real.pi⁻¹ : ℝ) • (∫ w, e₁ w) +
    I * ((Real.pi⁻¹ : ℝ) • ∫ w, e₂ w) - I * ((Real.pi⁻¹ : ℝ) • ∫ w, e₃ w) = _
  rw [mul_smul_comm, mul_smul_comm, ← smul_sub, ← smul_add, ← smul_sub, hsum]
  rfl

end

section

open Complex

/-- The boundary integral of an area Cauchy transform equals `2i` times the
source's area integral over the rectangle. The source need only be integrable
and essentially bounded; it may be nonzero on the contour. -/
theorem rectangleBoundaryIntegral_areaCauchyTransform {source : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hs : Integrable source) (hbound : ∀ᵐ w, ‖source w‖ ≤ A)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rectangleBoundaryIntegral (areaCauchyTransform source) a b c d =
      2 * I * ∫ w : ℂ in Ioo a b ×ℂ Ioo c d, source w := by
  rw [rectangle_area_interchange hA hs hbound hab hcd]
  have heval : (∫ w : ℂ, source w *
      rectangleBoundaryIntegral (fun z => (z - w)⁻¹) a b c d) =
      (2 * Real.pi * I) * ∫ w : ℂ in Ioo a b ×ℂ Ioo c d, source w := by
    calc
      _ = ∫ w : ℂ, (Ioo a b ×ℂ Ioo c d).indicator
          (fun w => (2 * Real.pi * I) * source w) w := by
        apply integral_congr_ae
        filter_upwards [rectangle_kernel_ae hab hcd] with w hw
        rw [hw]
        by_cases hmem : w ∈ Ioo a b ×ℂ Ioo c d
        · simp only [indicator_of_mem hmem]
          ring
        · simp only [indicator_of_notMem hmem, mul_zero]
      _ = (2 * Real.pi * I) * ∫ w : ℂ in Ioo a b ×ℂ Ioo c d, source w := by
        rw [integral_indicator (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet,
          integral_const_mul]
  rw [heval, Complex.real_smul, ofReal_inv]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
