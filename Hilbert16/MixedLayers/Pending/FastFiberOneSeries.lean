import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
/-!
# The linear fiber as a product of series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `MvPowerSeries.ext`; at `d` write `d = equivFunOnFinite.symm ⇑d`
(`Finsupp.equivFunOnFinite_symm_coe`), unfold `ser`, `fastFiberOne` and apply
`mixedCoefficientProduct_eq_cf`. -/
/-- The normalized linear fiber is the product of the seed and the balanced reciprocal. -/
theorem fastFiberOne_ser (S : MixedSpec) (x : MixedChartParameter S) :
    ser (fun μ => fastFiberOne S μ x) =
      ser (fastLinearSeed S x) * ser (fastBalancedReciprocal S x) := by
  ext d
  simpa [fastFiberOne, cf, ser, MvPowerSeries.coeff_apply,
    Finsupp.equivFunOnFinite_symm_coe] using
    (mixedCoefficientProduct_eq_cf (fastLinearSeed S x) (fastBalancedReciprocal S x) (⇑d))

end Hilbert16.MixedLayers
