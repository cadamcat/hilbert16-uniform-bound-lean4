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
# Below Good Tail

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- An exponential gap absorbs the fixed polylogarithmic gap-speed bound
with any prescribed positive common tolerance. -/
theorem exists_exp_gap_polynomial_small (D K : ℝ) (N : ℕ) {δ : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ g r : ℝ, T ≤ g →
      r ≤ D * g * (1 + Real.log g) ^ N →
      Real.exp (-g + 2) * (1 + K * r) ≤ δ := by
  let M := Real.exp 2 * (1 + K * D)
  have hM : 0 < M := mul_pos (Real.exp_pos _) (by nlinarith)
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 by norm_num)).const_mul_left M).bound hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro g r hg hrate
  have hg1 : 1 ≤ g := (le_max_left _ _).trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog0 := Real.log_nonneg hg1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hg1)
  have hpow : (1 + Real.log g) ^ N ≤ g ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hrate' : r ≤ D * g ^ (N + 1) := by
    calc
      _ ≤ D * g * (1 + Real.log g) ^ N := hrate
      _ ≤ D * g * g ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hg0)
      _ = _ := by rw [pow_succ]; ring
  have hpower : 1 ≤ g ^ (N + 1) := one_le_pow₀ hg1
  have hinside : 1 + K * r ≤ (1 + K * D) * g ^ (N + 1) := by
    have hpay := mul_le_mul_of_nonneg_left hrate' hK
    nlinarith
  have hnum : Real.exp 2 * (1 + K * r) ≤ M * g ^ (N + 1) := by
    simpa only [M, mul_assoc] using
      mul_le_mul_of_nonneg_left hinside (Real.exp_pos 2).le
  have hb := hT g ((le_max_right _ _).trans hg)
  rw [Real.norm_of_nonneg (mul_nonneg hM.le (pow_nonneg hg0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  calc
    Real.exp (-g + 2) * (1 + K * r) = (Real.exp 2 * (1 + K * r)) / Real.exp g := by
      rw [show -g + 2 = 2 - g by ring, Real.exp_sub]
      ring
    _ ≤ (M * g ^ (N + 1)) / Real.exp g := div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ ≤ δ := (div_le_iff₀ (Real.exp_pos _)).mpr hb

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
