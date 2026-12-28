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
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Rectangle Kernel

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

open Complex

/-- The positively oriented boundary integral for ordered rectangle endpoints. -/
noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

end

section

open Complex

/-- horizontal inv intervalIntegrable. -/
theorem horizontal_inv_intervalIntegrable (a b c : ℝ) (hc : c ≠ 0) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume a b := by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀ (by fun_prop)
  intro x hx
  have him := congrArg Complex.im hx
  simpa using hc (by simpa using him)

end

section

open Complex

/-- horizontal inv integral re. -/
theorem horizontal_inv_integral_re (a b c : ℝ) (hc : c ≠ 0) :
    (∫ x : ℝ in a..b, ((x : ℂ) + c * I)⁻¹).re =
      (Real.log (c ^ 2 + b ^ 2) - Real.log (c ^ 2 + a ^ 2)) / 2 := by
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (horizontal_inv_intervalIntegrable a b c hc)
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm]
  have heq : (fun x : ℝ => (((x : ℂ) + c * I)⁻¹).re) =
      (fun x : ℝ => x / (c ^ 2 + x ^ 2)) := by
    funext x
    simp [Complex.inv_re, Complex.normSq_apply, pow_two, add_comm]
  rw [heq]
  exact integral_id_div_sq_add_sq hc

end

section

open Complex

/-- horizontal inv integral im. -/
theorem horizontal_inv_integral_im (a b c : ℝ) (hc : c ≠ 0) :
    (∫ x : ℝ in a..b, ((x : ℂ) + c * I)⁻¹).im =
      Real.arctan (a / c) - Real.arctan (b / c) := by
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm
    (horizontal_inv_intervalIntegrable a b c hc)
  simp only [Complex.imCLM_apply] at hcomm
  rw [← hcomm]
  have heq : (fun x : ℝ => (((x : ℂ) + c * I)⁻¹).im) =
      (fun x : ℝ => -(c / (c ^ 2 + x ^ 2))) := by
    funext x
    simp [Complex.inv_im, Complex.normSq_apply, pow_two, add_comm, neg_div]
  rw [heq, intervalIntegral.integral_neg, integral_div_sq_add_sq]
  ring

end

section

open Complex

/-- vertical inv integral. -/
theorem vertical_inv_integral (a b c : ℝ) :
    I * (∫ y : ℝ in a..b, ((c : ℂ) + y * I)⁻¹) =
      ∫ y : ℝ in a..b, ((y : ℂ) + (-c) * I)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  change I * ((c : ℂ) + y * I)⁻¹ = ((y : ℂ) + (-c) * I)⁻¹
  have heq : (c : ℂ) + y * I = I * ((y : ℂ) + (-c) * I) := by
    linear_combination c * I_mul_I
  rw [heq, mul_inv_rev]
  rw [mul_left_comm, mul_inv_cancel₀ I_ne_zero, mul_one]

end

section

open Complex

/-- arctan ratio pair. -/
theorem arctan_ratio_pair {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.arctan (x / y) + Real.arctan (y / x) =
      if 0 < x / y then Real.pi / 2 else -(Real.pi / 2) := by
  by_cases h : 0 < x / y
  · rw [ite_eq_left h, ← inv_div x y, Real.arctan_inv_of_pos h]
    ring
  · have hn : x / y < 0 := lt_of_le_of_ne (le_of_not_gt h) (div_ne_zero hx hy)
    rw [ite_eq_right h, ← inv_div x y, Real.arctan_inv_of_neg hn]
    ring

end

section

open Complex

/-- The inverse kernel has integral `2πi` around a rectangle containing its pole. -/
theorem rectangleBoundaryIntegral_inv_of_contains_zero {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectangleBoundaryIntegral (fun z => z⁻¹) a b c d = 2 * Real.pi * I := by
  have ha0 := ne_of_lt ha
  have hb0 := ne_of_gt hb
  have hc0 := ne_of_lt hc
  have hd0 := ne_of_gt hd
  unfold rectangleBoundaryIntegral
  rw [vertical_inv_integral, vertical_inv_integral]
  simp only [← ofReal_neg]
  apply Complex.ext
  · simp only [sub_re, add_re, horizontal_inv_integral_re a b c hc0,
      horizontal_inv_integral_re a b d hd0,
      horizontal_inv_integral_re c d (-b) (neg_ne_zero.mpr hb0),
      horizontal_inv_integral_re c d (-a) (neg_ne_zero.mpr ha0)]
    norm_num [neg_sq, mul_re, mul_im]
    rw [add_comm (b ^ 2) (d ^ 2), add_comm (b ^ 2) (c ^ 2),
      add_comm (a ^ 2) (d ^ 2), add_comm (a ^ 2) (c ^ 2)]
    ring
  · simp only [sub_im, add_im, horizontal_inv_integral_im a b c hc0,
      horizontal_inv_integral_im a b d hd0,
      horizontal_inv_integral_im c d (-b) (neg_ne_zero.mpr hb0),
      horizontal_inv_integral_im c d (-a) (neg_ne_zero.mpr ha0)]
    norm_num [div_neg, Real.arctan_neg, mul_im, mul_re]
    have hac := arctan_ratio_pair ha0 hc0
    have had := arctan_ratio_pair ha0 hd0
    have hbc := arctan_ratio_pair hb0 hc0
    have hbd := arctan_ratio_pair hb0 hd0
    rw [ite_eq_left (div_pos_of_neg_of_neg ha hc)] at hac
    rw [ite_eq_right (not_lt.mpr (div_neg_of_neg_of_pos ha hd).le)] at had
    rw [ite_eq_right (not_lt.mpr (div_neg_of_pos_of_neg hb hc).le)] at hbc
    rw [ite_eq_left (div_pos hb hd)] at hbd
    linarith

end

section

open Complex

/-- Translation of the function translates all four rectangle coordinates. -/
theorem rectangleBoundaryIntegral_comp_sub (f : ℂ → ℂ) (w : ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral (fun z => f (z - w)) a b c d =
      rectangleBoundaryIntegral f (a - w.re) (b - w.re) (c - w.im) (d - w.im) := by
  have hxy (x y : ℝ) : ((x : ℂ) + y * I) - w =
      ((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  unfold rectangleBoundaryIntegral
  simp_rw [hxy]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ =>
    f ((x : ℂ) + ((c - w.im : ℝ) : ℂ) * I))]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ =>
    f ((x : ℂ) + ((d - w.im : ℝ) : ℂ) * I))]
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ =>
    f (((b - w.re : ℝ) : ℂ) + y * I))]
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ =>
    f (((a - w.re : ℝ) : ℂ) + y * I))]

end

section

open Complex

/-- A rectangle surrounding the pole has inverse-kernel integral `2πi`. -/
theorem rectangleBoundaryIntegral_sub_inv_of_mem {a b c d : ℝ} {w : ℂ}
    (ha : a < w.re) (hb : w.re < b) (hc : c < w.im) (hd : w.im < d) :
    rectangleBoundaryIntegral (fun z => (z - w)⁻¹) a b c d = 2 * Real.pi * I := by
  rw [rectangleBoundaryIntegral_comp_sub]
  exact rectangleBoundaryIntegral_inv_of_contains_zero (sub_neg.mpr ha)
    (sub_pos.mpr hb) (sub_neg.mpr hc) (sub_pos.mpr hd)

end

section

open Complex

/-- The inverse-kernel boundary integral vanishes if the pole lies outside
the closed rectangle. -/
theorem rectangleBoundaryIntegral_sub_inv_of_notMem {a b c d : ℝ} {w : ℂ}
    (hw : w ∉ Set.uIcc a b ×ℂ Set.uIcc c d) :
    rectangleBoundaryIntegral (fun z => (z - w)⁻¹) a b c d = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹)
      (Set.uIcc a b ×ℂ Set.uIcc c d) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.inv (by fun_prop)
    exact sub_ne_zero.mpr (fun heq => hw (heq ▸ hz))
  simpa only [rectangleBoundaryIntegral, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun z => (z - w)⁻¹)
      (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) hdiff

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
