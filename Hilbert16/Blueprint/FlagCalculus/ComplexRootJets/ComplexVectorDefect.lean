import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests

/-!
# `complexVectorDefect`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def complexVectorDefect {p q : ℕ} (h : Fin p) (f : ComplexSpace p → ComplexSpace q) :
    ComplexSpace p → ComplexSpace q := fun y j => inputDefect h (fun z => f z j) y
