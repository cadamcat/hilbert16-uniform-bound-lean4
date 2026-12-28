import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `zeroPositiveArguments`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Erase only the positive slow-profile inputs, retaining the clock
correction, negative-profile amplitudes and ordinary parameters. -/
def zeroPositiveArguments (S : SlowProfileList) {p : ℕ}
    (z : ComplexSpace (S.count + 1 + p)) : ComplexSpace (S.count + 1 + p) :=
  fun i => if 0 < Fin.append (additiveSlowWeight S) (fun _ : Fin p => 0) i then 0 else z i
