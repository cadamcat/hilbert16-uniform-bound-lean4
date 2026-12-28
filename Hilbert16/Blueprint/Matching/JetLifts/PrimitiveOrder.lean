import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `primitiveOrder`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def primitiveOrder : TerminalExpression P → ℕ
  | .constant _ | .coordinate _ | .affineExponential _ _ | .rationalPower _ _ => 0
  | .primitive _ word => word.length
  | .add f g | .mul f g => max f.primitiveOrder g.primitiveOrder
  | .inv f => f.primitiveOrder
  | .analytic _ _ args => Finset.univ.sup (fun j => (args j).primitiveOrder)
