import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet

/-!
# `PiecewiseTaylorData.jump`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The jump is the right derivative minus the left derivative at the
actual selected seam, including the value jump at order zero. -/
def PiecewiseTaylorData.jump {q seams N : ℕ} (D : PiecewiseTaylorData q seams N)
    (i : Fin seams) (a : ℕ) : ComplexSpace q :=
  residualCurveJet a (D.residual i.succ) (D.cut (i.val + 1)) -
    residualCurveJet a (D.residual i.castSucc) (D.cut (i.val + 1))
