import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Prove the three series equalities coefficientwise. Split on zero imbalance; in the off-balance branch Rat.cast_ne_zero gives a nonzero complex divisor and multiplication cancels it. Balanced coefficients of the diagonal and of the primitive vanish.
Constants: exact identities for the zero-balanced primitive; no analytic or summability hypotheses. -/
theorem fast_diagonal_primitive_spec (S : MixedSpec)
    (f : FastSeries (S.left.count + S.right.count)) :
    wderiv (imbW S) (fastOffPrimitive S f) = f - fastBalancedPart S f ∧
      fastBalancedPart S (wderiv (imbW S) f) = 0 ∧
      fastBalancedPart S (fastOffPrimitive S f) = 0 := by
  classical
  have series_ext {g h : FastSeries (S.left.count + S.right.count)}
      (hcoeff : ∀ μ, cf g μ = cf h μ) : g = h := by
    apply MvPowerSeries.ext
    intro d
    simpa [cf] using hcoeff (Finsupp.equivFunOnFinite d)
  have hfirst (μ : MixedFastIndex S) :
      cf (wderiv (imbW S) (fastOffPrimitive S f)) μ =
        cf f μ - cf (fastBalancedPart S f) μ := by
    by_cases hμ : mixedChartImbalance S μ = 0
    · simp [cf_wderiv, cf_ser, fastOffPrimitive, fastBalancedPart, imbW, hμ]
    · have hW : imbW S μ ≠ 0 := by
        change (mixedChartImbalance S μ : ℂ) ≠ 0
        exact_mod_cast hμ
      simp only [cf_wderiv, cf_ser, fastOffPrimitive, fastBalancedPart, hμ]
      simp only [ite_false, sub_zero]
      field_simp [hW]
  have hsecond (μ : MixedFastIndex S) :
      cf (fastBalancedPart S (wderiv (imbW S) f)) μ = 0 := by
    by_cases hμ : mixedChartImbalance S μ = 0
    · simp [cf_ser, fastBalancedPart, hμ]
      rw [cf_wderiv]
      simp [imbW, hμ]
    · simp [cf_ser, fastBalancedPart, hμ]
  have hthird (μ : MixedFastIndex S) :
      cf (fastBalancedPart S (fastOffPrimitive S f)) μ = 0 := by
    by_cases hμ : mixedChartImbalance S μ = 0
    · simp [cf_ser, fastBalancedPart, fastOffPrimitive, hμ]
    · simp [cf_ser, fastBalancedPart, fastOffPrimitive, hμ]
  exact ⟨series_ext hfirst, series_ext hsecond, series_ext hthird⟩

end Hilbert16.MixedLayers
