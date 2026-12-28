import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge

/-!
# `WordMatchingSystem.firstPoint`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def WordMatchingSystem.firstPoint (W : WordMatchingSystem)
    (x : Space (2 * W.links + W.auxiliary)) : Plane :=
  wordEndpoint (W.endpoints x) ⟨0, W.nonempty⟩
