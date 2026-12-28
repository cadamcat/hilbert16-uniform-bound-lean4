import Hilbert16.Blueprint.Elimination.Monomials.AtAnchor
import Hilbert16.Blueprint.Elimination.Monomials.CurrentMonomial
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `TwoSidedModerate`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

/-- A moderate monomial has both upper and lower power bounds at the actual
reference anchors. No comparison at two different ordinary inputs is assumed. -/
def TwoSidedModerate (C : CurrentScaleChart F n) (W : CurrentWidth C)
    (exponent : Space m) : Prop :=
  ∃ N : ℕ, ∀ᶠ q in atTop,
    W.atAnchor q ^ N ≤ currentMonomial C exponent q (C.point q) ∧
      currentMonomial C exponent q (C.point q) ≤ (W.atAnchor q ^ N)⁻¹
