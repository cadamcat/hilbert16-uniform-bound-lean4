import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBTailRequest.actual`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def AdditiveBTailRequest.actual {S : AdditiveBSpec} (r : AdditiveBTailRequest S)
    (T : AdditiveBResidualTransformation S) (kind : Bool) (d : ℕ)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (v : ComplexSpace r.dimension) : ℂ :=
  match r with
  | .left m => iteratedDeriv d (fun u => T.leftTail kind m upper q R (x.1, u) v) x.2
  | .right n => iteratedDeriv d (fun u => T.rightTail kind n upper q R (x.1, u) v) x.2
