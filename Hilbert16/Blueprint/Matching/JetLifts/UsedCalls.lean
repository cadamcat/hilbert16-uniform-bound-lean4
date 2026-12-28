import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `usedCalls`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def usedCalls : TerminalExpression P → Finset (Fin calls)
  | .constant _ | .coordinate _ | .affineExponential _ _ | .rationalPower _ _ => ∅
  | .primitive j _ => {j}
  | .add f g | .mul f g => f.usedCalls ∪ g.usedCalls
  | .inv f => f.usedCalls
  | .analytic _ _ args => Finset.univ.biUnion (fun j => (args j).usedCalls)
