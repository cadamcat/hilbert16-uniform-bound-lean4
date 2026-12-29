import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex

/-!
# `AdditiveBFormalArray`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

abbrev AdditiveBFormalArray (S : AdditiveBSpec) :=
  Bool → AdditiveFastIndex S → ℕ → AdditiveBSlowArguments S → ℂ
