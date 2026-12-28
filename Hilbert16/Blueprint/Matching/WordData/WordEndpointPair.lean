import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations

/-!
# `wordEndpointPair`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def wordEndpointPair {k : ℕ} (x : Space (2 * k)) (j : Fin k) : Space 4 :=
  endpointPair (wordEndpoint x j) (wordEndpoint x (cyclicNext j))
