import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge

/-!
# `wordEndpoint`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def wordEndpoint {k : ℕ} (x : Space (2 * k)) (j : Fin k) : Plane :=
  (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩)
