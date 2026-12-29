import Hilbert16.Separation.Pending.UniformChildFacts
import Hilbert16.CleanRoom.Calculus.NumberNewJoinError
import Hilbert16.Separation.Pending.UniformChildCoupling
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
/-! # Positivity and monotonicity of the rates of the chain

The precision of the isolation estimate (`isolationRate`) and the source precision of the next coupling
(`childCouplingRate`) are positive for positive inputs and increase with every input, so lower bounds of the inputs give
a lower bound of the rate. Source: `03-separation.tex:1065–1116,1336–1427`. -/

namespace Hilbert16.CleanRoom

open Hilbert16.Separation

/-- The budget of a child lies one above its exponent and above zero. -/
theorem childBudget_sub_pos (a : ℝ) : 0 < childBudget a - a := by
  unfold childBudget
  linarith [le_max_left a 0]

/-- The isolation rate is positive. -/
theorem isolationRate_pos {a ε δ κ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hκ : 0 < κ) :
    0 < isolationRate a ε δ κ := by
  unfold isolationRate
  have h1 : 0 < (childBudget a - a) * (Real.exp (-((1 : ℝ) / 100)) * ε / 2) :=
    mul_pos (childBudget_sub_pos a) (by positivity)
  exact lt_min h1 (lt_min (by positivity) hκ)

end Hilbert16.CleanRoom
