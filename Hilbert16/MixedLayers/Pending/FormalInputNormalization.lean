import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma fastSeries_ext {n : ℕ} {s t : FastSeries n}
    (h : ∀ μ, cf s μ = cf t μ) : s = t := by
  ext d
  simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using h (⇑d)

private lemma cf_neg {n : ℕ} (f : FastSeries n) (μ : Fin n → ℕ) :
    cf (-f) μ = -cf f μ := by
  simp [cf]

private lemma fastBalancedPart_neg (S : MixedSpec)
    (f : FastSeries (S.left.count + S.right.count)) :
    fastBalancedPart S (-f) = -fastBalancedPart S f := by
  apply fastSeries_ext
  intro μ
  simp only [fastBalancedPart, cf_ser, cf_neg]
  by_cases h : mixedChartImbalance S μ = 0 <;>
    simp [h]

private lemma fastBalancedPart_idempotent (S : MixedSpec)
    (f : FastSeries (S.left.count + S.right.count)) :
    fastBalancedPart S (fastBalancedPart S f) = fastBalancedPart S f := by
  apply fastSeries_ext
  intro μ
  simp only [fastBalancedPart, cf_ser]
  by_cases h : mixedChartImbalance S μ = 0 <;>
    simp [h]

/-- Source: `08-mixed.tex:836–870,1084–1110`.

The initial input coefficient is state-constant. For state coefficient0 split q=0 or successor; O.compensated_inverse makes the positive part coefficient0 vanish, and O.diagonal_inverse makes the remaining off-balance primitive balanced-zero (expand the coefficient definition to handle negation). Each beta is literally a balanced projection; its idempotence follows by fast-series coefficient extensionality and the zero-imbalance test.
Constants: zero balanced input state constant and balanced beta at every formal degree; no source field assumptions. -/
theorem fastFormalInput_normalization (S : MixedSpec)
    (O : FastFormalOperatorBounds S) (g : StateSeries (S.left.count + S.right.count)) :
    PowerSeries.X * PowerSeries.derivative (fastFormalInputCoefficient S g 0) = 0 ∧
      (∀ q : ℕ, fastBalancedPart S
        (PowerSeries.coeff 0 (fastFormalInputCoefficient S g q)) = 0) ∧
      ∀ q : ℕ, fastBalancedPart S (fastFormalInputBeta S g q) = fastFormalInputBeta S g q := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fastFormalInputCoefficient]
  · intro q
    cases q with
    | zero =>
        have hcoeff : PowerSeries.coeff 0 (fastFormalInputCoefficient S g 0) =
            -fastOffPrimitive S (PowerSeries.coeff 1 g) := by
          simp [fastFormalInputCoefficient]
        rw [hcoeff, fastBalancedPart_neg, (O.diagonal_inverse _).2.2]
        simp
    | succ q =>
        let U := fastFormalInputPositive S g q (fastFormalInputCoefficient S g q)
        let F := PowerSeries.coeff 0 (g * PowerSeries.derivative U)
        have hU0 : PowerSeries.coeff 0 U = 0 := by
          change PowerSeries.coeff 0 (stateCompensatedPrimitive
            (vwderiv (imbW S) (fastFormalInputCoefficient S g q) +
              g * PowerSeries.derivative (fastFormalInputCoefficient S g q) +
              if q = 0 then PowerSeries.derivative g else 0)) = 0
          exact (O.compensated_inverse _).1
        have hcoeff : PowerSeries.coeff 0
            (fastFormalInputCoefficient S g (q + 1)) =
              -fastOffPrimitive S F := by
          change PowerSeries.coeff 0 (U - PowerSeries.C (fastOffPrimitive S F)) = _
          have hUconst : PowerSeries.constantCoeff U = 0 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff]
            exact hU0
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          simp [hUconst]
        rw [hcoeff, fastBalancedPart_neg, (O.diagonal_inverse F).2.2]
        simp
  · intro q
    cases q with
    | zero =>
        exact fastBalancedPart_idempotent S (PowerSeries.coeff 1 g)
    | succ q =>
        let U := fastFormalInputPositive S g q (fastFormalInputCoefficient S g q)
        exact fastBalancedPart_idempotent S
          (PowerSeries.coeff 0 (g * PowerSeries.derivative U))

end Hilbert16.MixedLayers
