import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBFieldTaylor`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Original independent derivatives of `G` at zero fast variables and
state increment zero, before inserting the transformation. -/
def additiveBFieldTaylor (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (μ : Fin (S.left.count + S.right.count + 1) → ℕ) : ℂ :=
  profileTaylorCoefficient (p := 0) μ (fun y => additiveBFieldValue G S upper q R x
    (fun i => y (Fin.castAdd 1 i)) (x.2 + y (Fin.last (S.left.count + S.right.count)))) 0
