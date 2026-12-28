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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Decay
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Envelope
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Uniform Decay

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- The horizontal source split has a common left mass bound and an
exponentially small right tail. The constant precedes all strip and source
parameters. -/
theorem exists_areaCauchyTransform_split_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (lo hi ub M R : ℝ) (a : ℂ → ℂ),
      lo ≤ hi → 0 ≤ M → ub ≤ R → AEStronglyMeasurable a volume →
      (∀ᵐ w, ‖a w‖ ≤ M * stripSourceEnvelope lo hi ub w) →
      ∀ z : ℂ, R < z.re →
        ‖areaCauchyTransform a z‖ ≤
          Real.pi⁻¹ * (M * ((hi - lo) * Real.exp (-ub))) / (z.re - R) +
            C * (1 + (hi - lo)) * M * Real.exp (-R) := by
  obtain ⟨C, hC, hstrip⟩ := exists_areaCauchyTransform_strip_bound
  refine ⟨C, hC, ?_⟩
  intro lo hi ub M R a hwidth hM hubR hmeas henv z hsep
  classical
  obtain ⟨ha, hall⟩ := hstrip lo hi ub M a hwidth hM hmeas henv
  let s : Set ℂ := {w | w.re ≤ R}
  have hs : MeasurableSet s := by
    change MeasurableSet ((fun w : ℂ => w.re) ⁻¹' Iic R)
    exact measurableSet_Iic.preimage (by fun_prop : Measurable (fun w : ℂ => w.re))
  let a₀ : ℂ → ℂ := s.indicator a
  let a₁ : ℂ → ℂ := sᶜ.indicator a
  have ha₀ : Integrable a₀ := ha.indicator hs
  have ha₁ : Integrable a₁ := ha.indicator hs.compl
  have henv₁ : ∀ᵐ w, ‖a₁ w‖ ≤ M * stripSourceEnvelope lo hi R w := by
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
  have hb : Integrable (fun w : ℂ => M * stripSourceEnvelope lo hi ub w) :=
    (integrable_stripSourceEnvelope lo hi ub).const_mul M
  have hL1 : (∫ w : ℂ, ‖a₀ w‖) ≤ M * ((hi - lo) * Real.exp (-ub)) := by
    calc
      _ ≤ ∫ w : ℂ, ‖a w‖ := integral_mono_ae ha₀.norm ha.norm
        (Eventually.of_forall (fun w => norm_indicator_le_norm_self (s := s) a w))
      _ ≤ ∫ w : ℂ, M * stripSourceEnvelope lo hi ub w := integral_mono_ae ha.norm hb henv
      _ = _ := by rw [integral_const_mul, integral_stripSourceEnvelope lo hi ub hwidth]
  have hsupp : ∀ᵐ w : ℂ, R < w.re → a₀ w = 0 :=
    Eventually.of_forall (fun w hw => by
      exact indicator_of_notMem (show w ∉ s from not_le.mpr hw) a)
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
      Real.pi⁻¹ * (M * ((hi - lo) * Real.exp (-ub))) / (z.re - R) := by
    calc
      _ ≤ Real.pi⁻¹ * (∫ w : ℂ, ‖a₀ w‖) / (z.re - R) :=
        norm_areaCauchyTransform_of_left_support ha₀ hsupp hsep
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr Real.pi_pos.le))
        (sub_pos.mpr hsep).le
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hleft (hright z).2)

end

section

/-- One nonnegative vanishing modulus bounds the transforms of every source
under the same exponential strip envelope, at every imaginary coordinate. -/
theorem exists_areaCauchyTransform_common_decay_modulus
    (lo hi ub M : ℝ) (hwidth : lo ≤ hi) (hM : 0 ≤ M) :
    ∃ δ : ℝ → ℝ, (∀ u, 0 ≤ δ u) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ a : ℂ → ℂ, AEStronglyMeasurable a volume →
        (∀ᵐ w, ‖a w‖ ≤ M * stripSourceEnvelope lo hi ub w) →
        ∀ z, ‖areaCauchyTransform a z‖ ≤ δ z.re := by
  obtain ⟨C, hC, hsplit⟩ := exists_areaCauchyTransform_split_bound
  obtain ⟨B, hB, hglobal⟩ := exists_areaCauchyTransform_strip_bound
  let L := Real.pi⁻¹ * (M * ((hi - lo) * Real.exp (-ub)))
  let T := C * (1 + (hi - lo)) * M
  let threshold := max (2 * ub) 0
  let tail : ℝ → ℝ := fun u => L / (u / 2) + T * Real.exp (-(u / 2))
  let δ : ℝ → ℝ := fun u => if threshold < u then tail u else
    B * (1 + (hi - lo)) * M * Real.exp (-ub)
  have hW : 0 ≤ hi - lo := sub_nonneg.mpr hwidth
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hhalf : Tendsto (fun u : ℝ => u / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hleft : Tendsto (fun u : ℝ => L / (u / 2)) atTop (𝓝 0) :=
      hhalf.const_div_atTop L
    have hright : Tendsto (fun u : ℝ => T * Real.exp (-(u / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hhalf).const_mul T
    simpa only [add_zero] using hleft.add hright
  have heq : tail =ᶠ[atTop] δ := by
    filter_upwards [eventually_gt_atTop threshold] with u hu
    simp only [δ, ite_eq_left hu]
  refine ⟨δ, ?_, htail.congr' heq, ?_⟩
  · intro u
    dsimp only [δ]
    split_ifs with hu
    · have hu0 : 0 < u := (le_max_right _ _).trans_lt hu
      exact add_nonneg (div_nonneg hL (by positivity))
        (mul_nonneg hT (Real.exp_pos _).le)
    · positivity
  · intro a hmeas henv z
    dsimp only [δ]
    split_ifs with hz
    · have hu0 : 0 < z.re := (le_max_right _ _).trans_lt hz
      have hub : ub ≤ z.re / 2 := by
        have := (le_max_left _ _).trans_lt hz
        linarith
      have hsep : z.re / 2 < z.re := by linarith
      have h := hsplit lo hi ub M (z.re / 2) a hwidth hM hub hmeas henv z hsep
      simpa only [tail, L, T, show z.re - z.re / 2 = z.re / 2 by ring] using h
    · exact ((hglobal lo hi ub M a hwidth hM hmeas henv).2 z).2

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
