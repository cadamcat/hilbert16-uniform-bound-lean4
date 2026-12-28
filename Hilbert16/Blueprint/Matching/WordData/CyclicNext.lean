import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems

/-!
# `cyclicNext`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def cyclicNext {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
