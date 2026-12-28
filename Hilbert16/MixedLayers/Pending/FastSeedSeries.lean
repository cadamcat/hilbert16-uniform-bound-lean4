import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.OperationSeries
/-!
# The unnormalized linear fiber is an exponential
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `MvPowerSeries.ext`; at each index use `cf`, `cf_ser`, unfold `fastLinearSeed`
and apply `mixedCoefficientAnalytic_eq_cf`. The constant coefficient `fastLinearLog S x 0` is `0`
(`mixedChartImbalance S 0 = 0`: unfold the charges, `Pi.zero_apply`, `Nat.cast_zero`,
`mul_zero`, `Finset.sum_const_zero`), so `C 0 = 0`, `sub_zero`, and
`iteratedDeriv j Complex.exp 0 = 1` (`iteratedDeriv_eq_iterate`, `Complex.iter_deriv_exp`,
`Complex.exp_zero`). Convert between `cf` and `MvPowerSeries.coeff` with
`Finsupp.equivFunOnFinite_symm_coe`. -/
/-- The unnormalized linear fiber is the exponential of `Δ⁻¹ (b - β)`. -/
theorem fastLinearSeed_ser (S : MixedSpec) (x : MixedChartParameter S) :
    ser (fastLinearSeed S x) =
      scomp (fun j => 1 / (j.factorial : ℂ)) (ser (fastLinearLog S x)) := by
  have h0 : fastLinearLog S x 0 = 0 := by simp [fastLinearLog, mixedChartImbalance_zero]
  have hc : (fun j => iteratedDeriv j Complex.exp (fastLinearLog S x 0) / (j.factorial : ℂ)) =
      fun j => 1 / (j.factorial : ℂ) := by
    funext j
    rw [h0, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
  ext d
  have key : ∀ (s t : FastSeries (S.left.count + S.right.count)),
      (∀ μ, cf s μ = cf t μ) → MvPowerSeries.coeff d s = MvPowerSeries.coeff d t := by
    intro s t hst
    have := hst (⇑d)
    simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using this
  refine key _ _ fun μ => ?_
  rw [cf_ser, fastLinearSeed, mixedCoefficientAnalytic_eq_cf, hc, h0, map_zero, sub_zero]

end Hilbert16.MixedLayers
