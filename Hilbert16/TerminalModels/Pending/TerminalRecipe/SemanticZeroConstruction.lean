import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
/-! # Actual and formal zero of the same scalar -/

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A scalar vanishes on its full independent real room and on both formal
signs. The original packet core and data remain the indices of the witness.
Source: `03-separation.tex:222–253`; `11-counting.tex:872–894`. -/
def SemanticZeroRecipe {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) : Prop :=
  (∀ x ∈ P.core.realDomain, P.value x = 0) ∧ P.core.tree.array.IsZero

end Hilbert16.TerminalModels.TerminalRecipe
