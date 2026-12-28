import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Positive room functions

An explicit room is a formula in the room data. Outside the data of actual
specifications such a formula may fail to be positive; `roomPos` replaces a
nonpositive value by one, which changes nothing on actual specifications.
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- A real number, replaced by one when it is not positive. -/
def roomPos (x : ℝ) : ℝ := if 0 < x then x else 1

theorem roomPos_pos (x : ℝ) : 0 < roomPos x := by
  unfold roomPos
  split_ifs with h
  · exact h
  · exact one_pos

theorem roomPos_of_pos {x : ℝ} (h : 0 < x) : roomPos x = x := if_pos h

end Hilbert16.MixedLayers
