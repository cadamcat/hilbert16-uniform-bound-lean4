import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.ProfileBounds
import Hilbert16.TerminalAnnuli.ScalarExistence
/-!
# The state domain of the residual additive passage on vector states

The state domain and the residual additive field, read on vector states of dimension one.
Source: 06-additive.tex:160-166.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace AddBRoom

variable {S : AdditiveBSpec} (M : AddBRoom S)

/-- The state-domain lift to vector states of dimension one. -/
def vecDomain : Set (Space (bDim S) × ℝ × Space 1) :=
  {w | (w.1, w.2.1, w.2.2 0) ∈ M.stateDomain}

end AddBRoom

/-- The residual additive field on vector states of dimension one. -/
def addBVecField (S : AdditiveBSpec) (w : Space (bDim S) × ℝ × Space 1) : Space 1 :=
  fun _ => addBFormula S w.1 w.2.1 (w.2.2 0)

end Hilbert16.PowerAnnuli
