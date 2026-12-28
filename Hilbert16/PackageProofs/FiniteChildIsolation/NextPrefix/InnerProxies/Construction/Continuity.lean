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
# Continuity

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

open Metric

/-- localCauchyMass. -/
noncomputable def localCauchyMass (r : ℝ) : ℝ :=
  ∫ w : ℂ in ball 0 r, ‖w‖⁻¹

end

section

open Metric

/-- tendsto localCauchyMass. -/
theorem tendsto_localCauchyMass : Tendsto localCauchyMass (𝓝 0) (𝓝 0) := by
  let k : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (fun w : ℂ => ‖w‖⁻¹)
  have hk : Integrable k :=
    (integrableOn_inv_norm_ball 1).integrable_indicator measurableSet_ball
  have hmeas : ∀ᶠ r : ℝ in 𝓝 0, AEStronglyMeasurable
      ((ball (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹)) volume :=
    Eventually.of_forall (fun r =>
      (measurable_norm.inv.indicator measurableSet_ball).aestronglyMeasurable)
  have hdom : ∀ᶠ r : ℝ in 𝓝 0, ∀ᵐ w : ℂ,
      ‖(ball (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) w‖ ≤ k w := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ ball (0 : ℂ) r
      · have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.le hw
        simpa only [k, indicator_of_mem hw, indicator_of_mem hw1,
          Real.norm_eq_abs, abs_inv, abs_norm] using (le_refl (‖w‖⁻¹))
      · simp only [indicator_of_notMem hw, norm_zero]
        exact indicator_nonneg (fun v _ => inv_nonneg.mpr (norm_nonneg v)) w
  have hpoint : ∀ᵐ w : ℂ, Tendsto
      (fun r : ℝ => (ball (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) w)
      (𝓝 0) (𝓝 0) := by
    exact Eventually.of_forall fun w => by
      by_cases hw : w = 0
      · subst w
        have heq : (fun r : ℝ =>
            (ball (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) 0) = fun _ => 0 := by
          funext r
          by_cases hr : (0 : ℂ) ∈ ball 0 r <;> simp [hr]
        rw [heq]
        exact tendsto_const_nhds
      · have heq : ∀ᶠ r : ℝ in 𝓝 0,
            (ball (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) w = 0 := by
          filter_upwards [gt_mem_nhds (norm_pos_iff.mpr hw)] with r hr
          have hout : w ∉ ball (0 : ℂ) r := by
            simpa only [mem_ball, dist_zero_right] using (not_lt.mpr hr.le)
          exact indicator_of_notMem hout _
        apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝 0) (𝓝 0)).congr'
        filter_upwards [heq] with r hr
        exact hr.symm
  have hlim := tendsto_integral_filter_of_dominated_convergence k hmeas hdom hk hpoint
  change Tendsto (fun r : ℝ => ∫ w : ℂ in ball 0 r, ‖w‖⁻¹) (𝓝 0) (𝓝 0)
  simpa only [integral_indicator measurableSet_ball, integral_zero] using hlim

end

section

open Metric

/-- norm areaCauchyTransform of ball support. -/
theorem norm_areaCauchyTransform_of_ball_support
    {a : ℂ → ℂ} {A r : ℝ} {c z : ℂ} (hA : 0 ≤ A) (hr : 0 < r)
    (hbound : ∀ᵐ w : ℂ, ‖a w‖ ≤ A)
    (hsupp : ∀ w : ℂ, w ∉ ball c r → a w = 0) (hz : z ∈ ball c r) :
    ‖areaCauchyTransform a z‖ ≤ Real.pi⁻¹ * A * localCauchyMass (2 * r) := by
  let k₀ : ℂ → ℝ := (ball (0 : ℂ) (2 * r)).indicator (fun w : ℂ => ‖w‖⁻¹)
  let k : ℂ → ℝ := fun w => k₀ (w - z)
  have hk₀ : Integrable k₀ :=
    (integrableOn_inv_norm_ball (2 * r)).integrable_indicator measurableSet_ball
  have hk : Integrable k := hk₀.comp_sub_right z
  have hik : (∫ w : ℂ, k w) = localCauchyMass (2 * r) := by
    calc
      (∫ w : ℂ, k w) = ∫ w : ℂ, k₀ w := integral_sub_right_eq_self k₀ z
      _ = localCauchyMass (2 * r) := by
        rw [show (∫ w : ℂ, k₀ w) = ∫ w : ℂ in ball 0 (2 * r), ‖w‖⁻¹ from
          integral_indicator measurableSet_ball]
        rfl
  have hdom : ∀ᵐ w : ℂ, ‖a w / (z - w)‖ ≤ A * k w := by
    filter_upwards [hbound] with w hw
    by_cases hws : w ∈ ball c r
    · have hwr : ‖w - c‖ < r := by simpa only [mem_ball, dist_eq_norm] using hws
      have hzr : ‖c - z‖ < r := by
        simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
      have hwz : ‖w - z‖ < 2 * r := by
        have ht := norm_sub_le_norm_sub_add_norm_sub w c z
        linarith
      have hmem : w - z ∈ ball (0 : ℂ) (2 * r) := by
        simpa only [mem_ball, dist_zero_right] using hwz
      have hkw : k w = ‖z - w‖⁻¹ := by
        change (ball (0 : ℂ) (2 * r)).indicator (fun v : ℂ => ‖v‖⁻¹) (w - z) = _
        rw [indicator_of_mem hmem, norm_sub_rev]
      rw [norm_div, div_eq_mul_inv, hkw]
      exact mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr (norm_nonneg _))
    · rw [hsupp w hws, zero_div, norm_zero]
      exact mul_nonneg hA
        (indicator_nonneg (fun v _ => inv_nonneg.mpr (norm_nonneg v)) (w - z))
  have hraw : ‖∫ w : ℂ, a w / (z - w)‖ ≤ A * localCauchyMass (2 * r) := by
    calc
      ‖∫ w : ℂ, a w / (z - w)‖ ≤ ∫ w : ℂ, A * k w :=
        norm_integral_le_of_norm_le (hk.const_mul A) hdom
      _ = A * localCauchyMass (2 * r) := by rw [integral_const_mul, hik]
  calc
    ‖areaCauchyTransform a z‖ = Real.pi⁻¹ * ‖∫ w : ℂ, a w / (z - w)‖ := by
      rw [areaCauchyTransform, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr Real.pi_pos)]
    _ ≤ Real.pi⁻¹ * (A * localCauchyMass (2 * r)) :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * A * localCauchyMass (2 * r) := by ring

end

section

open Metric

/-- continuousAt areaCauchyTransform of away support. -/
theorem continuousAt_areaCauchyTransform_of_away_support
    {a : ℂ → ℂ} {c : ℂ} {r : ℝ} (ha : Integrable a) (hr : 0 < r)
    (hsupp : ∀ w : ℂ, w ∈ ball c r → a w = 0) :
    ContinuousAt (areaCauchyTransform a) c := by
  have hmeas : ∀ᶠ z : ℂ in 𝓝 c,
      AEStronglyMeasurable (fun w : ℂ => a w / (z - w)) volume :=
    Eventually.of_forall (fun z => ha.aestronglyMeasurable.div₀ (by fun_prop))
  have hdom : ∀ᶠ z : ℂ in 𝓝 c, ∀ᵐ w : ℂ,
      ‖a w / (z - w)‖ ≤ ‖a w‖ / (r / 2) := by
    filter_upwards [ball_mem_nhds c (half_pos hr)] with z hz
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ ball c r
      · rw [hsupp w hw, zero_div, norm_zero]
        exact div_nonneg (le_refl 0) (half_pos hr).le
      · have hcw : r ≤ ‖c - w‖ := by
          simpa only [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hw
        have hcz : ‖c - z‖ < r / 2 := by
          simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
        have hsep : r / 2 ≤ ‖z - w‖ := by
          have ht := norm_sub_le_norm_sub_add_norm_sub c z w
          linarith
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) hsep
  have hcont : ∀ᵐ w : ℂ, ContinuousAt (fun z : ℂ => a w / (z - w)) c := by
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ ball c r
      · simp only [hsupp w hw, zero_div]
        exact continuousAt_const
      · have hne : c - w ≠ 0 := by
          intro heq
          have hwc : w = c := (sub_eq_zero.mp heq).symm
          exact hw (by simpa only [hwc] using (mem_ball_self hr))
        exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne
  exact (continuousAt_of_dominated hmeas hdom (ha.norm.div_const _) hcont).const_smul
    (Real.pi⁻¹ : ℝ)

end

section

open Metric

/-- areaCauchyTransform split. -/
theorem areaCauchyTransform_split {a : ℂ → ℂ} {s : Set ℂ} {z : ℂ}
    (hs : MeasurableSet s) (hint : Integrable (fun w : ℂ => a w / (z - w))) :
    areaCauchyTransform a z =
      areaCauchyTransform (s.indicator a) z + areaCauchyTransform (sᶜ.indicator a) z := by
  have hfun (t : Set ℂ) : (fun w : ℂ => t.indicator a w / (z - w)) =
      t.indicator (fun w : ℂ => a w / (z - w)) := by
    funext w
    by_cases hw : w ∈ t <;> simp [hw]
  have hi₀ : Integrable (fun w : ℂ => s.indicator a w / (z - w)) := by
    rw [hfun]
    exact hint.indicator hs
  have hi₁ : Integrable (fun w : ℂ => sᶜ.indicator a w / (z - w)) := by
    rw [hfun]
    exact hint.indicator hs.compl
  have hsum : (fun w : ℂ => s.indicator a w / (z - w) + sᶜ.indicator a w / (z - w)) =
      (fun w : ℂ => a w / (z - w)) := by
    funext w
    by_cases hw : w ∈ s <;> simp [hw]
  unfold areaCauchyTransform
  rw [← smul_add, ← integral_add hi₀ hi₁, hsum]

end

section

open Metric

/-- The area Cauchy transform of an integrable, essentially bounded source is
continuous, even when the source itself is not continuous. -/
theorem continuous_areaCauchyTransform {a : ℂ → ℂ} {A : ℝ}
    (ha : Integrable a) (hA : 0 ≤ A) (hbound : ∀ᵐ w : ℂ, ‖a w‖ ≤ A) :
    Continuous (areaCauchyTransform a) := by
  obtain ⟨_, _, hgeneral⟩ := exists_areaCauchyTransform_bound
  have hall : ∀ z : ℂ, Integrable (fun w : ℂ => a w / (z - w)) :=
    fun z => (hgeneral a A hA ha hbound z).1
  apply continuous_iff_continuousAt.2
  intro c
  apply Metric.continuousAt_iff.2
  intro ε hε
  have hscale : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => 2 * r) := by fun_prop
    simpa only [mul_zero] using hcont.tendsto 0
  have hmass : Tendsto (fun r : ℝ => Real.pi⁻¹ * A * localCauchyMass (2 * r))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.pi⁻¹ * A)
      (𝓝 0) (𝓝 (Real.pi⁻¹ * A))).mul (tendsto_localCauchyMass.comp hscale)
    simpa only [Function.comp_def, mul_zero] using h.mono_left nhdsWithin_le_nhds
  have hsmall := hmass.eventually (gt_mem_nhds (by linarith : 0 < ε / 4))
  obtain ⟨r, hrsmall, hrpos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  let s : Set ℂ := ball c r
  let a₀ : ℂ → ℂ := s.indicator a
  let a₁ : ℂ → ℂ := sᶜ.indicator a
  have ha₁ : Integrable a₁ := ha.indicator measurableSet_ball.compl
  have hbound₀ : ∀ᵐ w : ℂ, ‖a₀ w‖ ≤ A :=
    hbound.mono (fun w hw => (norm_indicator_le_norm_self (s := s) a w).trans hw)
  have hsupp₀ : ∀ w : ℂ, w ∉ ball c r → a₀ w = 0 :=
    fun w hw => indicator_of_notMem hw a
  have hsupp₁ : ∀ w : ℂ, w ∈ ball c r → a₁ w = 0 :=
    fun w hw => indicator_of_notMem (notMem_compl_iff.mpr hw) a
  have hfar : ContinuousAt (areaCauchyTransform a₁) c :=
    continuousAt_areaCauchyTransform_of_away_support ha₁ hrpos hsupp₁
  obtain ⟨η, hη, hηbound⟩ := Metric.continuousAt_iff.mp hfar (ε / 2) (half_pos hε)
  refine ⟨min r η, lt_min hrpos hη, ?_⟩
  intro z hz
  have hzr : z ∈ ball c r := hz.trans_le (min_le_left _ _)
  have hzη : dist z c < η := hz.trans_le (min_le_right _ _)
  have hnearz : ‖areaCauchyTransform a₀ z‖ < ε / 4 :=
    (norm_areaCauchyTransform_of_ball_support hA hrpos hbound₀ hsupp₀ hzr).trans_lt hrsmall
  have hnearc : ‖areaCauchyTransform a₀ c‖ < ε / 4 :=
    (norm_areaCauchyTransform_of_ball_support hA hrpos hbound₀ hsupp₀
      (mem_ball_self hrpos)).trans_lt hrsmall
  rw [areaCauchyTransform_split (s := s) measurableSet_ball (hall z),
    areaCauchyTransform_split (s := s) measurableSet_ball (hall c)]
  calc
    dist (areaCauchyTransform a₀ z + areaCauchyTransform a₁ z)
        (areaCauchyTransform a₀ c + areaCauchyTransform a₁ c) ≤
        dist (areaCauchyTransform a₀ z) (areaCauchyTransform a₀ c) +
          dist (areaCauchyTransform a₁ z) (areaCauchyTransform a₁ c) := dist_add_add_le _ _ _ _
    _ ≤ (‖areaCauchyTransform a₀ z‖ + ‖areaCauchyTransform a₀ c‖) +
          dist (areaCauchyTransform a₁ z) (areaCauchyTransform a₁ c) := by
      exact add_le_add (dist_le_norm_add_norm _ _) le_rfl
    _ < ε := by linarith [hηbound hzη]

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
