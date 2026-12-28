import Hilbert16.Blueprint.Matching.AbsoluteZeros

/-!
# `wordsThrough`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def wordsThrough (r N : ℕ) : Finset (List (Fin r)) := by
  classical
  exact (Finset.range (N + 1)).biUnion fun n =>
    Finset.univ.image (fun f : Fin n → Fin r => List.ofFn f)
