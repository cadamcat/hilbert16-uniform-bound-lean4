import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope

/-!
# `additiveALinearSlope`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveALinearSlope (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) : ℂ :=
  (S.sign : ℂ) * (1 + lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)) +
    additiveAStateSlope G S upper q R x v / x.2.1
