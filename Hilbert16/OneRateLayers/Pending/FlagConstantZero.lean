import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# The zero constant array
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `ordinaryGermAt b (fun _ => 0)` takes the analytic branch (`analyticAt_const`) and `ComplexOrdinaryGerm.ofFun (fun _ => 0) _ = 0` by `Subtype.ext` (the germ of the zero function is `0`); then `map_zero` of `CoefficientArray.constantHom`. -/
/-- The constant array of the zero function is zero. -/
theorem flagConstant_zero (m : ℕ) {n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt, dif_pos analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = (0 : ComplexOrdinaryGerm b) := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
  rw [hz, map_zero]

end Hilbert16.OneRateLayers
