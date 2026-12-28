import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests

/-!
# `complexVectorJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def complexVectorJet {p q : ℕ} (word : List (ComplexDerivativeSlot p))
    (f : ComplexSpace p → ComplexSpace q) (y : ComplexSpace p) : ComplexSpace q :=
  fun j => complexIndependentJet word (fun z => f z j) y
