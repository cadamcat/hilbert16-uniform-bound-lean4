import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests

/-!
# `complexTubeSourceSlot`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def complexTubeSourceSlot {p q : ℕ} (s : ComplexDerivativeSlot p) :
    ComplexDerivativeSlot (p + q) := (Fin.castAdd q s.1, s.2)
