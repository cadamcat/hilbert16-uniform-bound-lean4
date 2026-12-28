import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfiles
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialArguments`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

def radialArguments (S : SlowProfileList) {p : ℕ} (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ComplexSpace (S.count + 1 + p) :=
  Fin.append (radialProfiles S q w (fun i => z (Fin.castAdd p i)))
    (fun i => z (Fin.natAdd (S.count + 1) i))
