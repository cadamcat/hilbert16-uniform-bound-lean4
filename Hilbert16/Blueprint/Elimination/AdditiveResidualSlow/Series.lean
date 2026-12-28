import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBFormalCoefficients.series`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- State and ordinary slots remain in the same formal primitive carrier. -/
def AdditiveBFormalCoefficients.series {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (A : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ) :
    AdditiveSlowSeries S.slow (1 + S.ordinaryDimension) length where
  degree := degree
  parameterCenter := additiveBSlowCenter S
  profileRadius := 4 * A.profileRadius
  profileRadius_positive := mul_pos (by norm_num) A.profileRadius_positive
  parameterRadius := 4 * A.ordinaryRadius
  parameterRadius_positive := mul_pos (by norm_num) A.ordinaryRadius_positive
  coefficient := fun e j => additiveBFormalEntry A.coefficient (entries e) j
  analytic := fun e j => A.analytic (entries e) j
  constant := A.constant length entries
  constant_positive := A.constant_positive length entries
  gevrey := fun e j x hx hη => A.gevrey length entries e j x ⟨hx, hη⟩
