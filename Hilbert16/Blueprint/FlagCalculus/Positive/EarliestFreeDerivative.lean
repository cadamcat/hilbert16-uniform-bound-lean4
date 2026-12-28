import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests

/-!
# `EarliestFreeDerivative`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A mixed derivative records the first differentiated free scale, not
merely the first slot in the derivative word. Source: 04-calculus.tex:588–605. -/
def EarliestFreeDerivative (word : List (ComplexDerivativeSlot (n + k))) (l : Fin k) : Prop :=
  (∃ imaginary, (Fin.natAdd n l, imaginary) ∈ word) ∧
    ∀ r imaginary, (Fin.natAdd n r, imaginary) ∈ word → F.freeNode l ≤ F.freeNode r
