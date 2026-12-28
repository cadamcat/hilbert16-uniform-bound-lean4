import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `layerFieldTaylor`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Finite Taylor coefficient of the actual rectified field at zero fast
variables and at the independent state. The last increment is a state
increment, distinct from the formal slow variable. -/
def layerFieldTaylor {S : LayerSpec} (R : LayerRectification S)
    (x : OneRatePoint S.ordinaryDimension) (ν : Fin ((layerFastDimension S) + 1) → ℕ) : ℂ :=
  profileTaylorCoefficient (p := 0) ν (fun y => R.field
    ((x.1, x.2.1 + y (Fin.last (layerFastDimension S)), x.2.2),
      fun i => y (Fin.castAdd 1 i))) 0
