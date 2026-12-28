import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-!
# Coordinates for successive-prefix exponent vectors

The ordinary finite-coordinate representation and the recursive lexicographic
representation describe the same exponent tuple. The latter carries the
successive-prefix support and finite extraction theorems.
-/

namespace Hilbert16.Blueprint

/-- Read an exponent tuple in first-coordinate-first order. -/
def exponentOfCoordinates : (m : ℕ) → Space m → Retest.FlagExponent m
  | 0, _ => PUnit.unit
  | m + 1, x => toLex (x 0, exponentOfCoordinates m (Fin.tail x))

/-- Recover the displayed real coordinates of a recursive exponent. -/
def exponentCoordinates : (m : ℕ) → Retest.FlagExponent m → Space m
  | 0, _ => Fin.elim0
  | m + 1, x => Fin.cons (ofLex x).1 (exponentCoordinates m (ofLex x).2)

@[simp]
theorem exponentCoordinates_ofCoordinates (m : ℕ) (x : Space m) :
    exponentCoordinates m (exponentOfCoordinates m x) = x := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    simp only [exponentOfCoordinates, exponentCoordinates, ofLex_toLex, ih]
    exact Fin.cons_self_tail x

@[simp]
theorem exponentOfCoordinates_coordinates (m : ℕ) (x : Retest.FlagExponent m) :
    exponentOfCoordinates m (exponentCoordinates m x) = x := by
  induction m with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ m ih =>
    simp only [exponentOfCoordinates, exponentCoordinates, Fin.cons_zero, Fin.tail_cons, ih]
    rfl

/-- The coordinate adapter retains every exponent, including negative prefixes. -/
def exponentCoordinateEquiv (m : ℕ) : Space m ≃ Retest.FlagExponent m where
  toFun := exponentOfCoordinates m
  invFun := exponentCoordinates m
  left_inv := exponentCoordinates_ofCoordinates m
  right_inv := exponentOfCoordinates_coordinates m

@[simp]
theorem exponentOfCoordinates_zero (m : ℕ) : exponentOfCoordinates m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (0, exponentOfCoordinates m 0) = 0
    rw [ih]
    rfl

end Hilbert16.Blueprint
