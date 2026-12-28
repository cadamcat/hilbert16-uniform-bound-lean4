import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedChartField`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Original field coefficient before graph or fiber substitution. -/
def mixedChartField (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (μ : MixedFastIndex S) (v : ℂ) : ℂ :=
  profileTaylorCoefficient (p := 0) μ (fun E => S.field.value
    (Fin.append (Fin.append (Fin.append (fun i => E (Fin.castAdd S.right.count i))
      (fun i => E (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => v)) η)) 0
