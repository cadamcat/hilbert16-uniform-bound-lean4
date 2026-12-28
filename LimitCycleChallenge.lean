import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Set.Card

/-!
# Uniform bounds for planar polynomial limit cycles

A periodic orbit is the image of a nonconstant periodic solution. It is a limit
cycle when an open neighborhood of that image contains no other periodic orbit.
Geometric images are counted once, without multiplicity.
-/

namespace Hilbert16

abbrev Plane := ℝ × ℝ

/-- A real polynomial vector field on the whole plane. -/
structure PolynomialVectorField where
  P : MvPolynomial (Fin 2) ℝ
  Q : MvPolynomial (Fin 2) ℝ

namespace PolynomialVectorField

/-- Both coordinate polynomials have total degree at most `d`. -/
def DegreeLE (V : PolynomialVectorField) (d : ℕ) : Prop :=
  V.P.totalDegree ≤ d ∧ V.Q.totalDegree ≤ d

/-- Evaluation of the two coordinate polynomials at a point of the plane. -/
def toFun (V : PolynomialVectorField) (z : Plane) : Plane :=
  let coordinates : Fin 2 → ℝ := fun i => if i = 0 then z.1 else z.2
  (MvPolynomial.eval coordinates V.P, MvPolynomial.eval coordinates V.Q)

end PolynomialVectorField

/-- A solution defined for every real time. Only periodic solutions are used
below; no completeness assumption is imposed on the vector field. -/
def IsSolution (V : PolynomialVectorField) (z : ℝ → Plane) : Prop :=
  ∀ t : ℝ, HasDerivAt z (V.toFun (z t)) t

/-- A geometric periodic orbit, with a positive period and nonconstant witness. -/
def IsPeriodicOrbit (V : PolynomialVectorField) (C : Set Plane) : Prop :=
  ∃ (z : ℝ → Plane) (T : ℝ),
    IsSolution V z ∧ 0 < T ∧ Function.Periodic z T ∧
      (∃ s t : ℝ, z s ≠ z t) ∧ C = Set.range z

/-- An isolated periodic orbit: the isolating open set contains no other
periodic orbit as a subset. -/
def IsLimitCycle (V : PolynomialVectorField) (C : Set Plane) : Prop :=
  IsPeriodicOrbit V C ∧
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ C' : Set Plane, IsPeriodicOrbit V C' → C' ⊆ U → C' = C

/-- The set of geometric limit cycles, with each image counted once. -/
def limitCycles (V : PolynomialVectorField) : Set (Set Plane) :=
  {C | IsLimitCycle V C}

/-- Uniform boundedness in the degree. Bounding extended cardinality by a
natural number asserts finiteness as well as a numerical bound. Degree zero is
included, as it is already covered by any bound for degree one. -/
def Statement : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ V : PolynomialVectorField,
    V.DegreeLE d → (limitCycles V).encard ≤ B

/-- For every degree there is one bound for the number of limit cycles of all real planar polynomial vector fields of that degree. -/
theorem Blueprint.main : Statement := by
  sorry

end Hilbert16
