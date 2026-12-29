import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint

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
