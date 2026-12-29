import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry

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
