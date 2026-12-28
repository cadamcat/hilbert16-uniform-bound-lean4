import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastGraphDivisor
import Hilbert16.MixedLayers.Pending.FastGraphFix
/-!
# Series form of the output graph equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. At `μ` with `A μ < N`: `cf_wderiv`, `MvPowerSeries.coeff_C_mul` and `cf_ser`
turn the left side into `(imb μ + x.1) * fastGraph S μ x`; by `mixedStateComposition_eq_cf`
(`fastGraph S 0 x = 0`: `fastGraphCoeff_fix`, `if_pos rfl`) the right side is
`mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ`. For `μ = 0` both
are `0` (the composition at `0` is the `(0, 0)` Taylor coefficient of the zero row). Otherwise
`fastGraphCoeff_fix` and `mul_div_cancel₀` with the nonzero divisor (`fastGraph_divisor`,
`‖x.1‖ > 0`). -/
/-- The output graph solves `(Δ + c) φ = g(X, Y, φ)` in the output quotient. -/
theorem fastGraph_series (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ) :
    AgreeOn (leftSet S N) (wderiv (imbW S) (graphSer S x) + MvPowerSeries.C x.1 * graphSer S x)
      (vcomp (fieldSer S x.2.2) (graphSer S x)) := by
  intro μ hμ
  have hφ0 : (fun ν => fastGraph S ν x) 0 = 0 := by
    simp [fastGraph, fastGraphCoeff, triangularFix, Function.iterate_succ_apply', fastGraphStep]
  have hcomp := mixedStateComposition_eq_cf S (fastField S x.2.2)
    (φ := fun ν => fastGraph S ν x) hφ0 μ
  have hcomp' : mixedStateComposition S (fastField S x.2.2)
      (fun ν => fastGraph S ν x) μ =
        cf (vcomp (fieldSer S x.2.2) (graphSer S x)) μ := by
    simpa [fieldSer, graphSer] using hcomp
  have hleft :
      cf (wderiv (imbW S) (graphSer S x) + MvPowerSeries.C x.1 * graphSer S x) μ =
        ((mixedChartImbalance S μ : ℂ) + x.1) * fastGraph S μ x := by
    have hser : cf (graphSer S x) μ = fastGraph S μ x := by
      simpa [graphSer] using (cf_ser (fun ν => fastGraph S ν x) μ)
    have hmul : cf (MvPowerSeries.C x.1 * graphSer S x) μ =
        x.1 * cf (graphSer S x) μ := by
      simp [cf, MvPowerSeries.coeff_C_mul]
    rw [show cf (wderiv (imbW S) (graphSer S x) +
        MvPowerSeries.C x.1 * graphSer S x) μ =
          cf (wderiv (imbW S) (graphSer S x)) μ +
            cf (MvPowerSeries.C x.1 * graphSer S x) μ by simp [cf],
      cf_wderiv, hmul, hser]
    simp [imbW]
    ring
  rw [hleft, ← hcomp']
  by_cases hμ0 : μ = 0
  · subst μ
    have hgraph0 : fastGraph S 0 x = 0 := by
      simp [fastGraph, fastGraphCoeff, triangularFix, Function.iterate_succ_apply', fastGraphStep]
    rw [hgraph0, hcomp']
    simp [cf, vcomp, fieldSer, taylorSeries, fastField, additiveFastDegree, ser,
      MvPowerSeries.coeff_apply]
  · have hfix :
        fastGraph S μ x =
          mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ /
            ((mixedChartImbalance S μ : ℂ) + x.1) := by
      simpa [fastGraph, fastGraphStep, hμ0] using
        (fastGraphCoeff_fix S x.1 x.2.2 μ)
    have hxnorm : 0 < ‖x.1‖ := by
      have hbase : 0 < 64 * ((N : ℝ) + 1) := by positivity
      exact lt_trans hbase hx.1
    have hdivpos : 0 < ‖x.1‖ / 2 := div_pos hxnorm (by norm_num)
    have hdivisor : ((mixedChartImbalance S μ : ℂ) + x.1) ≠ 0 := by
      have hbound := fastGraph_divisor S h hx hμ
      intro hz
      rw [hz, norm_zero] at hbound
      linarith
    calc
      ((mixedChartImbalance S μ : ℂ) + x.1) * fastGraph S μ x =
          ((mixedChartImbalance S μ : ℂ) + x.1) *
            (mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ /
              ((mixedChartImbalance S μ : ℂ) + x.1)) := by rw [hfix]
      _ = mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ :=
        mul_div_cancel₀ _ hdivisor

end Hilbert16.MixedLayers
