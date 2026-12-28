import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveAFormalStateSlope`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The independent formal state slope at zero state. The additional clock
correction slot is excluded from the original field arguments. -/
def additiveAFormalStateSlope (S : AdditiveASpec)
    (x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) : ℂ :=
  deriv (fun v : ℂ => S.field.value (Fin.append (Fin.append
    (fun i => x (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i)))
    (fun _ : Fin 1 => v)) (fun i => x (Fin.natAdd (S.slow.count + 1) i)))) 0
