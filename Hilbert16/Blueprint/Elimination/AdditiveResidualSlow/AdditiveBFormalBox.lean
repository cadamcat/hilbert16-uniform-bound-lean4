import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBFormalBox`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveBFormalBox (S : AdditiveBSpec) (profileRadius ordinaryRadius : ℝ) :
    Set (AdditiveBSlowArguments S) :=
  {x | ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
      profileRadius ∧
    ‖(fun i : Fin (1 + S.ordinaryDimension) => x (Fin.natAdd (S.slow.count + 1) i)) -
      additiveBSlowCenter S‖ < ordinaryRadius}
