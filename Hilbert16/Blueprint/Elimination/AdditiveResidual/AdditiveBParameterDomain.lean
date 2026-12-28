import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBParameterDomain`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveBParameterDomain (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) :
    Set (AdditiveBPoint S) :=
  {x | x.1.1 ∈ G.innerRoom upper q R ∧ x.1.2.1 ∈ G.domain upper q R ∧
    x.1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ∧
    ‖x.2 - (S.stateCenter : ℂ)‖ < stateRadius}
