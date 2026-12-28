import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial

/-!
# `ComplexTubeTrial.center`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def ComplexTubeTrial.center {p q N : ℕ} {P : ComplexTubeEquation p q}
    (T : ComplexTubeTrial P N) (y : ComplexSpace p) : ComplexSpace q :=
  fun j => realTaylor (N - 1) (fun u => (T.reference y u j : ℂ)) (T.anchor y) (T.height y)
