import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Preparation.Statements
/-! # Literal coordinate formulas for prepared analytic units -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- The signed shifted state on a preparation cell is its actual positive
distance to the selected center. -/
theorem prepared_oriented_distance {n N : ℕ} {cell : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (C : Preparation.PreparedFamily cell f)
    (z : Space (n + 1)) (hz : z ∈ cell) :
    C.side * (z (Fin.last n) - C.center (Fin.init z)) =
      |z (Fin.last n) - C.center (Fin.init z)| := by
  have hpositive := C.centerSign z hz
  rcases C.sideSign with hs | hs
  · rw [hs, one_mul] at hpositive ⊢
    exact (abs_of_pos hpositive).symm
  · rw [hs, neg_one_mul] at hpositive ⊢
    exact (abs_of_neg (neg_pos.mp hpositive)).symm

/-- Coefficients may themselves be previously compiled coordinate formulas.
The positive shifted state is a retained independent graph coordinate.
Source: 09-subdivision.tex:23–76; 11-counting.tex:315–338. -/
def preparedUnitExpression {D calls r : ℕ} {P : Fin calls → PrimitiveCall D}
    (coefficient : TerminalExpression P) (state : Fin D) (power : ℚ)
    (argumentCoefficient : Fin r → TerminalExpression P) (argumentPower : Fin r → ℚ)
    (unit : BoundedAnalyticOperation r) : TerminalExpression P :=
  .mul coefficient (.mul (.rationalPower state power)
    (.analytic r unit (fun j =>
      .mul (argumentCoefficient j) (.rationalPower state (argumentPower j)))))

theorem preparedUnitExpression_eval {D calls r : ℕ} {P : Fin calls → PrimitiveCall D}
    (coefficient : TerminalExpression P) (state : Fin D) (power : ℚ)
    (argumentCoefficient : Fin r → TerminalExpression P) (argumentPower : Fin r → ℚ)
    (unit : BoundedAnalyticOperation r) (x : Space D) :
    (preparedUnitExpression coefficient state power argumentCoefficient argumentPower unit).eval x =
      coefficient.eval x * Real.rpow (x state) (power : ℝ) *
        unit.value (fun j => (argumentCoefficient j).eval x *
          Real.rpow (x state) (argumentPower j : ℝ)) := by
  simp only [preparedUnitExpression, TerminalExpression.eval]
  ring

theorem preparedUnitExpression_regular {D calls r : ℕ} {P : Fin calls → PrimitiveCall D}
    (coefficient : TerminalExpression P) (state : Fin D) (power : ℚ)
    (argumentCoefficient : Fin r → TerminalExpression P) (argumentPower : Fin r → ℚ)
    (unit : BoundedAnalyticOperation r) (x : Space D)
    (hc : coefficient.RegularAt x) (hx : 0 < x state)
    (ha : ∀ j, (argumentCoefficient j).RegularAt x)
    (hunit : (fun j => (argumentCoefficient j).eval x * Real.rpow (x state) (argumentPower j : ℝ)) ∈
      Metric.ball unit.center unit.radius) :
    (preparedUnitExpression coefficient state power argumentCoefficient argumentPower unit).RegularAt x :=
  ⟨hc, hx, (fun j => ⟨ha j, hx⟩), hunit⟩

/-- The literal formula represents the ORIGINAL prepared function at every
point of its source cell with the stated coordinate ties. Nothing is assumed
about a transfer equation or a matched pair of endpoints. Parameter-only
coefficients may be encoded by their values without assuming their joint
analyticity in the original field parameters.
Source: 09-subdivision.tex:23–76; 11-counting.tex:315–338. -/
theorem prepared_family_expression_identity {n N D calls : ℕ}
    {cell : Set (Space (n + 1))} {f : Fin N → Space (n + 1) → ℝ}
    (C : Preparation.PreparedFamily cell f) (i : Fin N)
    {P : Fin calls → PrimitiveCall D}
    (coefficient : TerminalExpression P) (state : Fin D)
    (argumentCoefficient : Fin C.argumentCount → TerminalExpression P)
    (unit : BoundedAnalyticOperation C.argumentCount) (hunit : unit.value = C.unit i)
    (z : Space (n + 1)) (hz : z ∈ cell) (x : Space D)
    (hc : coefficient.eval x = C.coefficient i (Fin.init z))
    (hs : x state = C.side * (z (Fin.last n) - C.center (Fin.init z)))
    (ha : ∀ j, (argumentCoefficient j).eval x = C.argumentCoefficient j (Fin.init z)) :
    (preparedUnitExpression coefficient state (C.exponent i)
      argumentCoefficient C.argumentExponent unit).eval x = f i z := by
  rw [preparedUnitExpression_eval, hc, hs, prepared_oriented_distance C z hz, hunit]
  simp only [ha]
  exact (C.representation i z hz).symm

#print axioms prepared_family_expression_identity

end Hilbert16.TerminalModels
