import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBFieldValue`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveBFieldValue (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (fast : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  S.field.value (Fin.append (Fin.append (Fin.append (Fin.append
    (fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i))
    (fun i => fast (Fin.castAdd S.right.count i)))
    (fun i => fast (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => v))
    (fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)))
