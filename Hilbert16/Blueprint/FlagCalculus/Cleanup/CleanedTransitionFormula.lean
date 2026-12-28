import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `cleanedTransitionFormula`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Remove precisely the negative local exponents of the fixed truncation.
The original raw child support and its local representatives are unchanged. -/
def cleanedTransitionFormula (C : PacketCore Tag F n b) (t : TransitionRequest m)
    (terms : Finset ℝ) : PacketFormula C :=
  PacketFormula.transition t.sign t.band 0 ((terms.filter (0 ≤ ·)).toList)
