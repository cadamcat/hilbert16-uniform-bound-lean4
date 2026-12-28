import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `lateralFormalArguments`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def lateralFormalArguments (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (lateralSlowProfiles G S.slow upper q R x)
    (fun i => x.2.2 (Fin.natAdd (S.slow.count + 1) i))
