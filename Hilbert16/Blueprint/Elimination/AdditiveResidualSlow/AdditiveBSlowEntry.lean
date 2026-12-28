import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBSlowEntry`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

structure AdditiveBSlowEntry (S : AdditiveBSpec) where
  transform : Bool
  index : AdditiveFastIndex S
  stateOrder : ℕ
