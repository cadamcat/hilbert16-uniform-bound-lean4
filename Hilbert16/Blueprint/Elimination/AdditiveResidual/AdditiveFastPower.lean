import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex

/-!
# `additiveFastPower`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveFastPower (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℚ :=
  (∑ i, S.leftPower i * (μ (Fin.castAdd S.right.count i) : ℚ)) +
    ∑ i, S.rightPower i * (μ (Fin.natAdd S.left.count i) : ℚ)
