import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex

/-!
# `additiveLeftCharge`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveLeftCharge (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℕ :=
  ∑ i, S.left.weight i * μ (Fin.castAdd S.right.count i)
