import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveAFormalCoefficients.series`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The actual common analytic coefficient family supplies precisely the
formal word input of the normalized primitive construction. -/
def AdditiveAFormalCoefficients.series {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} (A : AdditiveAFormalCoefficients L)
    {length : ℕ} (entries : Fin length → AdditiveASlowEntry) (degree : Fin length → ℚ) :
    AdditiveSlowSeries S.slow S.ordinaryDimension length where
  degree := degree
  parameterCenter := complexify S.parameterCenter
  profileRadius := 4 * A.profileRadius
  profileRadius_positive := mul_pos (by norm_num) A.profileRadius_positive
  parameterRadius := 4 * A.parameterRadius
  parameterRadius_positive := mul_pos (by norm_num) A.parameterRadius_positive
  coefficient := fun e j => A.coefficient (entries e) j
  analytic := fun e j => A.analytic (entries e) j
  constant := A.constant length entries
  constant_positive := A.constant_positive length entries
  gevrey := fun e j x hx hη => A.gevrey length entries e j x hx hη
