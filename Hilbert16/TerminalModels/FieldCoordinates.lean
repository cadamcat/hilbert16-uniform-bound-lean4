import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.PolynomialCoordinates
/-! # Field-only coefficient parameters and physical clock coordinates -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

def fieldCoefficientParameter (d : ℕ) (V : PolynomialVectorField) :
    Space (connectorDimension d) := fun q =>
  let index := (Fintype.equivFin (ConnectorIndex d)).symm q
  (if index.1 = 0 then V.P else V.Q).coeff (bivariateExponent index.2.1 index.2.2)

def fieldCoefficientArray (d : ℕ) (p : Space (connectorDimension d)) (component : Fin 2)
    (i j : Fin (d + 1)) : ℝ := p (Fintype.equivFin (ConnectorIndex d) (component, i, j))

def clockCoefficientArray (d : ℕ) (p : Space (connectorDimension d)) (horizontal : Bool) :
    Fin (d + 1) → Fin (d + 1) → ℝ :=
  if horizontal then fieldCoefficientArray d p 0 else fun i j => fieldCoefficientArray d p 1 j i

def stateCoefficientArray (d : ℕ) (p : Space (connectorDimension d)) (horizontal : Bool) :
    Fin (d + 1) → Fin (d + 1) → ℝ :=
  if horizontal then fieldCoefficientArray d p 1 else fun i j => fieldCoefficientArray d p 0 j i

def fromClockCoordinates (horizontal : Bool) (x y : ℝ) : Plane :=
  if horizontal then (x, y) else (y, x)

@[simp] theorem fieldCoefficientParameter_first (d : ℕ) (V : PolynomialVectorField)
    (i j : Fin (d + 1)) :
    fieldCoefficientArray d (fieldCoefficientParameter d V) 0 i j =
      V.P.coeff (bivariateExponent i j) := by
  classical
  simp [fieldCoefficientArray, fieldCoefficientParameter]

@[simp] theorem fieldCoefficientParameter_second (d : ℕ) (V : PolynomialVectorField)
    (i j : Fin (d + 1)) :
    fieldCoefficientArray d (fieldCoefficientParameter d V) 1 i j =
      V.Q.coeff (bivariateExponent i j) := by
  classical
  simp [fieldCoefficientArray, fieldCoefficientParameter]

theorem coefficientPolynomial_transpose (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (x y : ℝ) :
    coefficientPolynomial d (fun i j => c j i) x y = coefficientPolynomial d c y x := by
  unfold coefficientPolynomial
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem field_toFun_pair (V : PolynomialVectorField) (x y : ℝ) :
    V.toFun (x, y) = (MvPolynomial.eval ![x, y] V.P, MvPolynomial.eval ![x, y] V.Q) := by
  have heq : (fun i : Fin 2 => if i = 0 then x else y) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  simp only [PolynomialVectorField.toFun, heq]

/-- The parameter vector depends only on the original field. Clock choices
merely permute its finite coefficient coordinates. -/
theorem clockCoefficientArray_eval (d : ℕ) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (horizontal : Bool) (x y : ℝ) :
    coefficientPolynomial d (clockCoefficientArray d (fieldCoefficientParameter d V) horizontal) x y =
      physicalClock horizontal (V.toFun (fromClockCoordinates horizontal x y)) := by
  cases horizontal
  · simp only [clockCoefficientArray, Bool.false_eq_true, ite_false, fromClockCoordinates,
      field_toFun_pair, physicalClock]
    rw [coefficientPolynomial_transpose]
    simpa [coefficientPolynomial] using (eval_rectangular_sum d V.Q hV.2 y x).symm
  · simp only [clockCoefficientArray, ite_true, fromClockCoordinates,
      field_toFun_pair, physicalClock]
    simpa [coefficientPolynomial] using (eval_rectangular_sum d V.P hV.1 x y).symm

theorem stateCoefficientArray_eval (d : ℕ) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (horizontal : Bool) (x y : ℝ) :
    coefficientPolynomial d (stateCoefficientArray d (fieldCoefficientParameter d V) horizontal) x y =
      physicalClock (!horizontal) (V.toFun (fromClockCoordinates horizontal x y)) := by
  cases horizontal
  · simp only [stateCoefficientArray, Bool.false_eq_true, ite_false, fromClockCoordinates,
      Bool.not_false, physicalClock, field_toFun_pair]
    rw [coefficientPolynomial_transpose]
    simpa [coefficientPolynomial] using (eval_rectangular_sum d V.P hV.1 y x).symm
  · simp only [stateCoefficientArray, ite_true, fromClockCoordinates,
      Bool.not_true, physicalClock, field_toFun_pair]
    simpa [coefficientPolynomial] using (eval_rectangular_sum d V.Q hV.2 x y).symm

#print axioms clockCoefficientArray_eval
#print axioms stateCoefficientArray_eval

end Hilbert16.TerminalModels
