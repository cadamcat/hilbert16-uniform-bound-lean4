import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveAParameterDomain`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveAParameterDomain (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (profileRadius parameterRadius : ℝ) (upper : Bool) (q R : ℝ) :
    Set (AdditiveLateralPoint S) :=
  {x | x.1 ∈ G.innerRoom upper q R ∧ x.2.1 ∈ G.domain upper q R ∧
    x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R}
