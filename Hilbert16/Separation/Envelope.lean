import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Hilbert16.Separation.Cauchy
/-!
Exponential source envelopes on a right half-strip. Their area integrals and
uniform bounds give the estimate for area Cauchy transforms used in
03-separation.tex:337–346, 352–360 and 838–853.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Separation

/-- The exponential envelope on the right half-strip with vertical interval
`[lo, hi]` and left start `ub`, extended by zero to the plane. -/
noncomputable def stripSourceEnvelope (lo hi ub : ℝ) (z : ℂ) : ℝ :=
  (Ioi ub).indicator (fun u : ℝ => Real.exp (-u)) z.re *
    (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) z.im

/-- Exponential strip envelopes are nonnegative everywhere. -/
theorem stripSourceEnvelope_nonneg (lo hi ub : ℝ) (z : ℂ) :
    0 ≤ stripSourceEnvelope lo hi ub z := by
  exact mul_nonneg
    (indicator_nonneg (fun u _ => (Real.exp_pos (-u)).le) z.re)
    (indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) z.im)

/-- The strip envelope is bounded by the exponential of its left start. -/
theorem stripSourceEnvelope_le (lo hi ub : ℝ) (z : ℂ) :
    stripSourceEnvelope lo hi ub z ≤ Real.exp (-ub) := by
  unfold stripSourceEnvelope
  by_cases hu : z.re ∈ Ioi ub
  · by_cases hv : z.im ∈ Icc lo hi
    · simp only [indicator_of_mem hu, indicator_of_mem hv, mul_one]
      exact Real.exp_le_exp.mpr (neg_le_neg (mem_Ioi.mp hu).le)
    · simp only [indicator_of_notMem hv, mul_zero]
      exact (Real.exp_pos _).le
  · simp only [indicator_of_notMem hu, zero_mul]
    exact (Real.exp_pos _).le

/-- The exponential strip envelope is area integrable. -/
theorem integrable_stripSourceEnvelope (lo hi ub : ℝ) :
    Integrable (stripSourceEnvelope lo hi ub) := by
  let f : ℝ → ℝ := (Ioi ub).indicator (fun u : ℝ => Real.exp (-u))
  let g : ℝ → ℝ := (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ))
  have hf : Integrable f :=
    (integrableOn_exp_neg_Ioi ub).integrable_indicator measurableSet_Ioi
  have hg : Integrable g :=
    (integrableOn_const (C := (1 : ℝ)) isCompact_Icc.measure_ne_top).integrable_indicator
      measurableSet_Icc
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
    (hf.mul_prod hg)

/-- Its area integral is the strip width times the exponential left tail. -/
theorem integral_stripSourceEnvelope (lo hi ub : ℝ) (hwidth : lo ≤ hi) :
    (∫ z : ℂ, stripSourceEnvelope lo hi ub z) = (hi - lo) * Real.exp (-ub) := by
  let f : ℝ → ℝ := (Ioi ub).indicator (fun u : ℝ => Real.exp (-u))
  let g : ℝ → ℝ := (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ))
  have hfint : (∫ u : ℝ, f u) = Real.exp (-ub) := by
    dsimp [f]
    rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]
  have hgint : (∫ v : ℝ, g v) = hi - lo := by
    dsimp [g]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hwidth]
    simp only [smul_eq_mul, mul_one]
  calc
    (∫ z : ℂ, stripSourceEnvelope lo hi ub z) =
        ∫ p : ℝ × ℝ, f p.1 * g p.2 := by
      simpa only [stripSourceEnvelope, f, g, Complex.measurableEquivRealProd_apply] using
        Complex.volume_preserving_equiv_real_prod.integral_comp'
          (fun p : ℝ × ℝ => f p.1 * g p.2)
    _ = (∫ u : ℝ, f u) * ∫ v : ℝ, g v := integral_prod_mul f g
    _ = (hi - lo) * Real.exp (-ub) := by rw [hfint, hgint, mul_comm]

/-- Sources with a common exponential envelope in a half-strip have uniformly
small area Cauchy transforms. A universal constant multiplies the explicit strip
width factor, independently of the left start, amplitude and source. -/
theorem exists_areaCauchyTransform_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (lo hi ub M : ℝ) (a : ℂ → ℂ), lo ≤ hi → 0 ≤ M →
      AEStronglyMeasurable a volume →
      (∀ᵐ z, ‖a z‖ ≤ M * stripSourceEnvelope lo hi ub z) →
      Integrable a ∧ ∀ z : ℂ,
        Integrable (fun w : ℂ => a w / (z - w)) ∧
        ‖areaCauchyTransform a z‖ ≤ C * (1 + (hi - lo)) * M * Real.exp (-ub) := by
  obtain ⟨C₀, hC₀, hgeneral⟩ := exists_areaCauchyTransform_bound
  refine ⟨C₀, hC₀, ?_⟩
  intro lo hi ub M a hwidth hM hmeas henv
  have hb : Integrable (fun z : ℂ => M * stripSourceEnvelope lo hi ub z) :=
    (integrable_stripSourceEnvelope lo hi ub).const_mul M
  have ha : Integrable a := hb.mono' hmeas henv
  have hbound : ∀ᵐ z : ℂ, ‖a z‖ ≤ M * Real.exp (-ub) := by
    filter_upwards [henv] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left (stripSourceEnvelope_le lo hi ub z) hM)
  have hL1 : (∫ z : ℂ, ‖a z‖) ≤ M * ((hi - lo) * Real.exp (-ub)) := by
    calc
      (∫ z : ℂ, ‖a z‖) ≤ ∫ z : ℂ, M * stripSourceEnvelope lo hi ub z :=
        integral_mono_ae ha.norm hb henv
      _ = M * ((hi - lo) * Real.exp (-ub)) := by
        rw [integral_const_mul, integral_stripSourceEnvelope lo hi ub hwidth]
  refine ⟨ha, fun z => ?_⟩
  obtain ⟨hint, hnorm⟩ := hgeneral a (M * Real.exp (-ub))
    (mul_nonneg hM (Real.exp_pos _).le) ha hbound z
  refine ⟨hint, hnorm.trans ?_⟩
  calc
    C₀ * (M * Real.exp (-ub) + ∫ w : ℂ, ‖a w‖) ≤
        C₀ * (M * Real.exp (-ub) + M * ((hi - lo) * Real.exp (-ub))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hL1) hC₀.le
    _ = C₀ * (1 + (hi - lo)) * M * Real.exp (-ub) := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_areaCauchyTransform_strip_bound
