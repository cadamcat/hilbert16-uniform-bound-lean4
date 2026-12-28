import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastGraphDivisor
import Hilbert16.MixedLayers.Pending.FastGraphFix
import Hilbert16.MixedLayers.Pending.FieldRowVanish
/-!
# The restricted output graph solves the graph equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `hA` makes `leftTrunc` the universal graph at `μ`. By
`mixedStateComposition_congr` the right side equals
`mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ`: rows `κ ≠ 0` of
`fastField` are those of `mixedChartField`; row `0` has zero Taylor coefficients on both
sides (`mixedChartField_zero_row`, using `‖x.2.2 - center‖ < ρ ≤ S.parameterRadius`); and
for `ν ≤ μ`, `A ν ≤ A μ < N` (`mixedChartCharge_mono`), so `leftTrunc` is the identity
there. If `μ = 0` both sides vanish (`fastGraphCoeff_fix`, `fastGraphStep`, `if_pos`; the
composition at `0` is the `(0, 0)` Taylor coefficient of row `0`, again
`mixedChartField_zero_row` — or apply the congruence with row `0` replaced first). Otherwise
`fastGraphCoeff_fix` gives `fastGraph S μ x = comp / (imb + x.1)` and the divisor is nonzero
by `fastGraph_divisor` (`‖x.1‖ > 0` from `hx.1`); `mul_div_cancel₀`. -/
/-- The restricted output graph solves `(Δ + c) φ = g(X, Y, φ)` below the cutoff. -/
theorem fastGraph_equation (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ) (hA : mixedChartLeftCharge S μ < N) :
    ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x =
      mixedStateComposition S (mixedChartField S x.2.2)
        (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  by_cases hμ : μ = 0
  · subst μ
    have hcomp : mixedStateComposition S (mixedChartField S x.2.2)
        (fun ν => leftTrunc S N (fastGraph S) ν x) 0 = 0 := by
      calc
        mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => leftTrunc S N (fastGraph S) ν x) 0 =
            mixedStateComposition S (fun _ _ => (0 : ℂ))
              (fun ν => leftTrunc S N (fastGraph S) ν x) 0 := by
                apply mixedStateComposition_congr
                · intro κ hκ j
                  have hκ0 : κ = 0 := by
                    funext i
                    exact Nat.eq_zero_of_le_zero (hκ i)
                  subst κ
                  simpa using mixedChartField_zero_row S h hη j
                · intro ν hν
                  rfl
        _ = 0 := by
          simp [mixedStateComposition, mixedStateTaylorPolynomial, finiteFastPolynomial]
    have hcoeff : fastGraphCoeff S x.1 x.2.2 0 = 0 := by
      simpa [fastGraphStep] using fastGraphCoeff_fix S x.1 x.2.2 0
    have hleft : leftTrunc S N (fastGraph S) 0 x = 0 := by
      simp [leftTrunc, hA, fastGraph, hcoeff]
    rw [hleft, hcomp]
    simp
  · have hcomp :
        mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => leftTrunc S N (fastGraph S) ν x) μ =
          mixedStateComposition S (fastField S x.2.2)
            (fun ν => fastGraphCoeff S x.1 x.2.2 ν) μ := by
      apply mixedStateComposition_congr
      · intro κ hκ j
        by_cases hκ0 : κ = 0
        · subst κ
          rw [mixedChartField_zero_row S h hη j]
          simp [fastField]
        · simp [fastField, hκ0]
      · intro ν hν
        have hνA : mixedChartLeftCharge S ν < N :=
          lt_of_le_of_lt (mixedChartCharge_mono S h hν).1 hA
        simp [leftTrunc, hνA, fastGraph]
    have hdiv : (mixedChartImbalance S μ : ℂ) + x.1 ≠ 0 := by
      have hxnorm : 0 < ‖x.1‖ := by
        exact lt_trans (by positivity) hx.1
      have hhalf : 0 < ‖x.1‖ / 2 := div_pos hxnorm (by norm_num)
      have hnorm : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ :=
        lt_of_lt_of_le hhalf (fastGraph_divisor S h hx hA)
      exact norm_pos_iff.mp hnorm
    have hfix := fastGraphCoeff_fix S x.1 x.2.2 μ
    have hfix' : fastGraphCoeff S x.1 x.2.2 μ =
        mixedStateComposition S (fastField S x.2.2)
          (fastGraphCoeff S x.1 x.2.2) μ /
            ((mixedChartImbalance S μ : ℂ) + x.1) := by
      simpa [fastGraphStep, hμ] using hfix
    calc
      ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x =
          ((mixedChartImbalance S μ : ℂ) + x.1) * fastGraphCoeff S x.1 x.2.2 μ := by
            simp [leftTrunc, hA, fastGraph]
      _ = ((mixedChartImbalance S μ : ℂ) + x.1) *
          (mixedStateComposition S (fastField S x.2.2)
            (fastGraphCoeff S x.1 x.2.2) μ /
              ((mixedChartImbalance S μ : ℂ) + x.1)) := by rw [hfix']
      _ = mixedStateComposition S (fastField S x.2.2)
            (fastGraphCoeff S x.1 x.2.2) μ := mul_div_cancel₀ _ hdiv
      _ = mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => leftTrunc S N (fastGraph S) ν x) μ := hcomp.symm

end Hilbert16.MixedLayers
