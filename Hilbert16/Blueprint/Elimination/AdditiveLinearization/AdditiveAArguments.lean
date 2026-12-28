import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveAArguments`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The field sees its original profile/state/ordinary slots; the separate
clock-correction profile is used by the linear diagonal. -/
def additiveAArguments (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append
    (fun i => lateralSlowProfiles G S.slow upper q R x (Fin.castAdd 1 i))
    (fun _ : Fin 1 => v))
    (fun i => x.2.2 (Fin.natAdd (S.slow.count + 1) i))
