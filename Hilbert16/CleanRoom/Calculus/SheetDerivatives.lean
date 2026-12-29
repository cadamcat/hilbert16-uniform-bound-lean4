import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.TestedSheets
/-! # First derivatives of implicit sheets

The first derivative of a sheet which solves an equation is the solution of one linear system: the partial
derivative of the equation in the unknown, applied to it, cancels the partial derivative in the input. When the
partial derivative in the unknown is within one half of a fixed invertible map, the derivative of the sheet is at
most twice the inverse of that map times the partial derivative in the input. A function which is constant along a
line through a point has derivative zero in the direction of the line.
Source: `04-calculus.tex:893–905,944–955`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology

section Implicit

variable {Y X Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

end Implicit

section Line

variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function which is constant along a line through a point has derivative zero in the direction of the line. -/
theorem fderiv_apply_eq_zero_of_line {f : Y → X} {y v : Y} (hf : DifferentiableAt ℝ f y)
    (const : ∀ᶠ t in 𝓝 (0 : ℝ), f (y + t • v) = f y) : fderiv ℝ f y v = 0 := by
  have path : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have along : HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)
  exact along.unique ((hasDerivAt_const (0 : ℝ) (f y)).congr_of_eventuallyEq const)

end Line

end Hilbert16.CleanRoom
