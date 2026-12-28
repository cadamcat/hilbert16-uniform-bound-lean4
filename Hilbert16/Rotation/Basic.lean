import Mathlib.Algebra.MvPolynomial.CommRing
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
/-!
# Constant rotations of planar polynomial vector fields

The rotation perturbation adds a fixed quarter-turn of the field at every point.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint

/-- The positive quarter-turn on the plane. -/
def quarterTurn (v : Plane) : Plane := (-v.2, v.1)

/-- The oriented area of two planar vectors. -/
def determinant (v w : Plane) : ℝ := v.1 * w.2 - v.2 * w.1

theorem determinant_quarterTurn (v : Plane) :
    determinant v (quarterTurn v) = v.1 ^ 2 + v.2 ^ 2 := by
  simp [determinant, quarterTurn]
  ring

theorem determinant_quarterTurn_pos {v : Plane} (hv : v ≠ (0, 0)) :
    0 < determinant v (quarterTurn v) := by
  rcases v with ⟨x, y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact False.elim (hv (Prod.ext hx hy))
      · exact Or.inr hy
    · exact Or.inl hx
  rw [determinant_quarterTurn]
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

/-- Evaluation of the rotated field is the corresponding pointwise linear combination. -/
theorem rotate_toFun (V : PolynomialVectorField) (μ : ℝ) (z : Plane) :
    (rotate V μ).toFun z =
      ((V.toFun z).1 - μ * (V.toFun z).2,
        (V.toFun z).2 + μ * (V.toFun z).1) := by
  simp [rotate, PolynomialVectorField.toFun]

/-- Constant rotation preserves every total-degree bound. -/
theorem rotate_degreeLE {V : PolynomialVectorField} {d : ℕ}
    (hV : V.DegreeLE d) (μ : ℝ) : (rotate V μ).DegreeLE d := by
  rcases hV with ⟨hP, hQ⟩
  constructor
  · change (V.P - MvPolynomial.C μ * V.Q).totalDegree ≤ d
    have hmul : (MvPolynomial.C μ * V.Q).totalDegree ≤ d := by
      calc
        (MvPolynomial.C μ * V.Q).totalDegree ≤
            (MvPolynomial.C μ).totalDegree + V.Q.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ d := by simpa using hQ
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hP hmul)
  · change (V.Q + MvPolynomial.C μ * V.P).totalDegree ≤ d
    have hmul : (MvPolynomial.C μ * V.P).totalDegree ≤ d := by
      calc
        (MvPolynomial.C μ * V.P).totalDegree ≤
            (MvPolynomial.C μ).totalDegree + V.P.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ d := by simpa using hP
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hQ hmul)

end Hilbert16.Rotation
