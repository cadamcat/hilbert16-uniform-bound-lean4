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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Envelope
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Decay

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- A source to the left of a vertical line has a Cauchy transform bounded
by its area mass divided by the horizontal separation. -/
theorem norm_areaCauchyTransform_of_left_support
    {a : ℂ → ℂ} {R : ℝ} (ha : Integrable a)
    (hsupp : ∀ᵐ w : ℂ, R < w.re → a w = 0)
    {z : ℂ} (hz : R < z.re) :
    ‖areaCauchyTransform a z‖ ≤
      Real.pi⁻¹ * (∫ w : ℂ, ‖a w‖) / (z.re - R) := by
  have hd : 0 < z.re - R := sub_pos.mpr hz
  have hdom : ∀ᵐ w : ℂ, ‖a w / (z - w)‖ ≤ ‖a w‖ / (z.re - R) := by
    filter_upwards [hsupp] with w hw
    by_cases hwR : w.re ≤ R
    · have hsep : z.re - R ≤ ‖z - w‖ := by
        have hre := Complex.re_le_norm (z - w)
        rw [Complex.sub_re] at hre
        linarith
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hd hsep
    · rw [hw (lt_of_not_ge hwR), zero_div, norm_zero]
      exact div_nonneg (le_refl 0) hd.le
  have hraw : ‖∫ w : ℂ, a w / (z - w)‖ ≤
      (∫ w : ℂ, ‖a w‖) / (z.re - R) := by
    calc
      ‖∫ w : ℂ, a w / (z - w)‖ ≤ ∫ w : ℂ, ‖a w‖ / (z.re - R) :=
        norm_integral_le_of_norm_le (ha.norm.div_const _) hdom
      _ = (∫ w : ℂ, ‖a w‖) / (z.re - R) := integral_div _ _
  calc
    ‖areaCauchyTransform a z‖ = Real.pi⁻¹ * ‖∫ w : ℂ, a w / (z - w)‖ := by
      rw [areaCauchyTransform, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr Real.pi_pos)]
    _ ≤ Real.pi⁻¹ * ((∫ w : ℂ, ‖a w‖) / (z.re - R)) :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * (∫ w : ℂ, ‖a w‖) / (z.re - R) := by ring

end

section

/-- On a fixed half-strip, an exponentially bounded source has an area Cauchy
transform tending uniformly to zero as the real part tends to infinity.
The filter imposes no restriction on the imaginary part of the evaluation point. -/
theorem tendsto_areaCauchyTransform_of_strip_envelope
    {lo hi ub M : ℝ} {a : ℂ → ℂ} (hwidth : lo ≤ hi) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable a volume)
    (henv : ∀ᵐ w : ℂ, ‖a w‖ ≤ M * stripSourceEnvelope lo hi ub w) :
    Tendsto (areaCauchyTransform a) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C, hC, hstrip⟩ := exists_areaCauchyTransform_strip_bound
  obtain ⟨ha, hall⟩ := hstrip lo hi ub M a hwidth hM hmeas henv
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have htailLim : Tendsto
      (fun R : ℝ => C * (1 + (hi - lo)) * M * Real.exp (-R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto
        (fun _ : ℝ => C * (1 + (hi - lo)) * M) atTop
        (𝓝 (C * (1 + (hi - lo)) * M))).mul Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htailLim.eventually (gt_mem_nhds hhalf))
  let R : ℝ := max ub R₀
  have hubR : ub ≤ R := le_max_left _ _
  have hRtail : C * (1 + (hi - lo)) * M * Real.exp (-R) < ε / 2 :=
    hR₀ R (le_max_right _ _)
  let s : Set ℂ := {w | w.re ≤ R}
  have hs : MeasurableSet s := by
    change MeasurableSet ((fun w : ℂ => w.re) ⁻¹' Iic R)
    exact measurableSet_Iic.preimage (by fun_prop : Measurable (fun w : ℂ => w.re))
  let a₀ : ℂ → ℂ := s.indicator a
  let a₁ : ℂ → ℂ := sᶜ.indicator a
  have ha₀ : Integrable a₀ := ha.indicator hs
  have ha₁ : Integrable a₁ := ha.indicator hs.compl
  have henv₁ : ∀ᵐ w : ℂ, ‖a₁ w‖ ≤ M * stripSourceEnvelope lo hi R w := by
    filter_upwards [henv] with w hw
    by_cases hws : w ∈ s
    · have hwc : w ∉ sᶜ := notMem_compl_iff.mpr hws
      simp only [a₁, indicator_of_notMem hwc, norm_zero]
      exact mul_nonneg hM (stripSourceEnvelope_nonneg lo hi R w)
    · have hwc : w ∈ sᶜ := hws
      have hRw : R < w.re := lt_of_not_ge hws
      have hOld : w.re ∈ Ioi ub := hubR.trans_lt hRw
      have hNew : w.re ∈ Ioi R := hRw
      have heq : stripSourceEnvelope lo hi ub w = stripSourceEnvelope lo hi R w := by
        simp only [stripSourceEnvelope, indicator_of_mem hOld, indicator_of_mem hNew]
      simpa only [a₁, indicator_of_mem hwc, ← heq] using hw
  obtain ⟨_, hright⟩ := hstrip lo hi R M a₁ hwidth hM ha₁.aestronglyMeasurable henv₁
  have hL1 : (∫ w : ℂ, ‖a₀ w‖) ≤ ∫ w : ℂ, ‖a w‖ :=
    integral_mono_ae ha₀.norm ha.norm
      (Eventually.of_forall (fun w => norm_indicator_le_norm_self (s := s) a w))
  have hsupp : ∀ᵐ w : ℂ, R < w.re → a₀ w = 0 :=
    Eventually.of_forall (fun w hw => by
      have hnot : w ∉ s := not_le.mpr hw
      exact indicator_of_notMem hnot a)
  have hleftLim : Tendsto
      (fun u : ℝ => Real.pi⁻¹ * (∫ w : ℂ, ‖a w‖) / (u - R)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun u : ℝ => u - R) atTop atTop := by
      apply tendsto_atTop.2
      intro B
      filter_upwards [eventually_ge_atTop (B + R)] with u hu
      linarith
    exact hshift.const_div_atTop _
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hleftLim.eventually (gt_mem_nhds hhalf))
  let S : ℝ := max (R + 1) S₀
  have hEventually : ∀ᶠ z : ℂ in comap Complex.re atTop, S ≤ z.re :=
    (tendsto_comap : Tendsto Complex.re (comap Complex.re atTop) atTop).eventually
      (eventually_ge_atTop S)
  filter_upwards [hEventually] with z hz
  have hsep : R < z.re := by
    have hRS : R + 1 ≤ S := le_max_left _ _
    linarith
  have hint₀ : Integrable (fun w : ℂ => a₀ w / (z - w)) := by
    have hfun : (fun w : ℂ => a₀ w / (z - w)) =
        s.indicator (fun w : ℂ => a w / (z - w)) := by
      funext w
      by_cases hws : w ∈ s <;> simp [a₀, hws]
    rw [hfun]
    exact ((hall z).1).indicator hs
  have hsum : (fun w : ℂ => a₀ w / (z - w) + a₁ w / (z - w)) =
      (fun w : ℂ => a w / (z - w)) := by
    funext w
    by_cases hws : w ∈ s <;> simp [a₀, a₁, hws]
  have hsplit : areaCauchyTransform a z =
      areaCauchyTransform a₀ z + areaCauchyTransform a₁ z := by
    unfold areaCauchyTransform
    rw [← smul_add, ← integral_add hint₀ (hright z).1, hsum]
  have hleft : ‖areaCauchyTransform a₀ z‖ ≤
      Real.pi⁻¹ * (∫ w : ℂ, ‖a w‖) / (z.re - R) := by
    calc
      ‖areaCauchyTransform a₀ z‖ ≤
          Real.pi⁻¹ * (∫ w : ℂ, ‖a₀ w‖) / (z.re - R) :=
        norm_areaCauchyTransform_of_left_support ha₀ hsupp hsep
      _ ≤ Real.pi⁻¹ * (∫ w : ℂ, ‖a w‖) / (z.re - R) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr Real.pi_pos.le))
          (sub_pos.mpr hsep).le
  have hsmallLeft : ‖areaCauchyTransform a₀ z‖ < ε / 2 :=
    hleft.trans_lt (hS₀ z.re ((le_max_right _ _).trans hz))
  have hsmallRight : ‖areaCauchyTransform a₁ z‖ < ε / 2 :=
    (hright z).2.trans_lt hRtail
  simp only [dist_zero_right]
  rw [hsplit]
  calc
    ‖areaCauchyTransform a₀ z + areaCauchyTransform a₁ z‖ ≤
        ‖areaCauchyTransform a₀ z‖ + ‖areaCauchyTransform a₁ z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsmallLeft hsmallRight
    _ = ε := by ring

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
