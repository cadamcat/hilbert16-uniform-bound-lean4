import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem

/-!
# `WordMatchingSystem.endpoints`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def WordMatchingSystem.endpoints (W : WordMatchingSystem)
    (x : Space (2 * W.links + W.auxiliary)) : Space (2 * W.links) :=
  fun j => x (Fin.castAdd W.auxiliary j)
