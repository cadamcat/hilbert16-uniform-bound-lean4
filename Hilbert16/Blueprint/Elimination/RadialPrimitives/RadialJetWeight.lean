import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialJetWeight`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- Only positive unscaled profile derivatives carry radial growth.
Negative-profile and ordinary parameter derivatives have weight zero. -/
def radialJetWeight (S : SlowProfileList) {p : ℕ}
    (word : List (Fin (S.count + 1 + p))) : ℚ :=
  (word.map (Fin.append (fun i => max (additiveSlowWeight S i) 0)
    (fun _ : Fin p => 0))).sum
