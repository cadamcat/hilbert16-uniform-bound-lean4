import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.Preparation.RegularDirection
/-!
# Linear coordinates adapted to a real analytic germ

An invertible linear chart sends a coordinate axis to any direction with a
nonzero coordinate. A nonzero analytic germ vanishing at the origin therefore
has positive finite vanishing order on a coordinate axis after such a change.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A linear chart whose distinguished coordinate axis maps to the given direction. -/
noncomputable def lineCoordinates {n : ℕ} (i : Fin n) (v : Space n) (hvi : v i ≠ 0) :
    Space n ≃L[ℝ] Space n := by
  let L : Space n ≃ₗ[ℝ] Space n :=
    { toFun := fun x j => if j = i then v i * x i else x j + v j * x i
      invFun := fun y j => if j = i then y i / v i else y j - v j * (y i / v i)
      left_inv := by
        intro x
        funext j
        by_cases hj : j = i
        · subst j
          simp [hvi]
        · simp [hj, hvi]
      right_inv := by
        intro y
        funext j
        by_cases hj : j = i
        · subst j
          simp <;> field_simp [hvi] <;> ring
        · simp [hj]
      map_add' := by
        intro x y
        funext j
        by_cases hj : j = i <;> simp [hj, mul_add] <;> ring
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j = i <;> simp [hj, smul_eq_mul] <;> ring }
  exact L.toContinuousLinearEquiv

/-- The chosen coordinate axis is mapped to the prescribed line. -/
theorem lineCoordinates_axis {n : ℕ} (i : Fin n) (v : Space n) (hvi : v i ≠ 0) (t : ℝ) :
    lineCoordinates i v hvi (Pi.single i t) = t • v := by
  funext j
  change (if j = i then v i * (Pi.single i t : Space n) i
    else (Pi.single i t : Space n) j + v j * (Pi.single i t : Space n) i) = t * v j
  by_cases hj : j = i
  · subst j
    simp [mul_comm]
  · simp [hj, Ne.symm hj, Pi.single_apply, mul_comm]

end Hilbert16.Preparation
