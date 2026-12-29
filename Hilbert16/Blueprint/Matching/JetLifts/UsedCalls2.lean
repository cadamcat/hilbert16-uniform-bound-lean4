import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls

/-!
# `TerminalSystem.usedCalls`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

end TerminalExpression

def TerminalSystem.usedCalls {a n m : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) : Finset (Fin E.callCount) :=
  (Finset.univ.biUnion (fun j => (E.equation j).usedCalls)) ∪
    (Finset.univ.biUnion (fun j => (E.margin j).usedCalls))
