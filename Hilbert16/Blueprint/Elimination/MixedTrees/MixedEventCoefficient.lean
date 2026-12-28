import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedEventCoefficient`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- An event's actual independent Taylor coefficient. For the damped
equation the expansion state is zero; otherwise it is the independent
bounded input. Source: `08-mixed.tex:306–325`. -/
def mixedEventCoefficient (S : MixedSpec) (μ : MixedFastIndex S) (arity : ℕ)
    (x : MixedCoefficientPoint S) : ℂ :=
  profileTaylorCoefficient (p := 0) (Fin.append μ (fun _ : Fin 1 => arity))
    (fun y => S.field.value (Fin.append (Fin.append (Fin.append
      (fun i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i)))
      (fun i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
        (fun _ : Fin 1 => (if S.damped then 0 else x.2.2.1) +
          y (Fin.last (S.left.count + S.right.count)))) x.2.2.2)) 0
