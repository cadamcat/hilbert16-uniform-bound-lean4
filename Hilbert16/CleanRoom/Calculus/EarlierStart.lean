import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # A free path started earlier

The free rules are global formulas with real coefficients, so the free logarithms of a path which follows them are real
on the whole real line and at least the clock `e^u` there. The free nodes are read from them, and the dependent nodes
from the dependency identity with the same smooth real backgrounds. So the same free logarithms, anchor and marks form a
free path with any earlier start; its real reference data are the old ones after the old start, and it follows the same
rules with a calibration of the caps at a later column.
Source: `02-flags.tex:288–336,352–364,389–392`; `04-calculus.tex:41–43,735–742`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped Classical ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

/-- The free node of the smallest scale is the clock. -/
theorem _root_.Hilbert16.Blueprint.FreePath.smallest_clock (P : FreePath F) (rules : FollowsFreeRules P) {l : Fin k}
    (smallest : F.freeNode l = P.smallestNode) (z : ℂ) : P.freeLog z l = Complex.exp z := by
  obtain ⟨A, q, B, tuning, rules⟩ := rules
  have top := P.smallest_last
  rcases rules l with ⟨_, formula⟩ | ⟨next, adjacent, _⟩ | ⟨length, chain, terminal, _, first, _⟩
  · exact (formula z).1
  · have := (F.freeNode next).isLt
    rw [smallest] at adjacent
    omega
  · have := (chain 0).isLt
    rw [smallest] at first
    omega

end Hilbert16.CleanRoom
