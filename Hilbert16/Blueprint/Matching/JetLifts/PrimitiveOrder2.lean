import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `TerminalSystem.primitiveOrder`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

end TerminalExpression

def TerminalSystem.primitiveOrder {a n m : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) : ℕ :=
  max (Finset.univ.sup (fun j => (E.equation j).primitiveOrder))
    (Finset.univ.sup (fun j => (E.margin j).primitiveOrder))
