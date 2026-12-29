import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue

/-!
# `additiveAStateSlope`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveAStateSlope (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) : ℂ :=
  deriv (additiveAFieldValue G S upper q R x) v
