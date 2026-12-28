import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `currentMonomial`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

/-- The exponent vector is fixed; the scale values are current functions. -/
def currentMonomial (C : CurrentScaleChart F n) (exponent : Space m)
    (q : ℕ) (x : Space (n + k)) : ℝ :=
  Real.exp (-(∑ i, exponent i * C.scale q x i))
