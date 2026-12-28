import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.PacketTests

/-!
# `complexTubeField`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Flattening retains all source and unknown inputs independently. -/
def complexTubeField {p q : ℕ} (P : ComplexTubeEquation p q) :
    ComplexSpace (p + q) → ComplexSpace q := fun z =>
  P.equation (fun j => z (Fin.castAdd q j), fun j => z (Fin.natAdd p j))
