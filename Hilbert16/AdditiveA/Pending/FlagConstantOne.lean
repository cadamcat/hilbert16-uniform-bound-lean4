import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# The constant array of the function one
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Proof sketch. As `flagConstant_zero` (OneRateLayers/Pending/FlagConstantZero.lean):
`ordinaryGermAt b (fun _ => 1)` takes the analytic branch (`analyticAt_const`), and
`ComplexOrdinaryGerm.ofFun (fun _ => 1) _ = 1` by `Subtype.ext` (the germ of the constant
function one is `1`); then `map_one` of `Retest.CoefficientArray.constantHom`. -/
/-- The constant array of the function one is one. -/
theorem flagConstant_one (m : ℕ) {n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (1 : ℂ)) = 1 := by
  classical
  rw [flagConstant, ordinaryGermAt, dif_pos analyticAt_const]
  change Hilbert16.Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
      (ComplexOrdinaryGerm.ofFun (fun _ => (1 : ℂ)) analyticAt_const) = 1
  rw [← map_one (Hilbert16.Retest.CoefficientArray.constantHom m
    (ComplexOrdinaryGerm b))]
  congr 1

end Hilbert16.AdditiveA
