import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Hilbert16.Preparation.RegularDirection
import Hilbert16.Preparation.Statements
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

/-- A nonzero analytic germ vanishing at the origin has regular linear coordinates. -/
theorem AnalyticAt.exists_regularCoordinates {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0)
    (hne : ¬ f =ᶠ[𝓝 (0 : Space n)] 0) :
    ∃ (i : Fin n) (L : Space n ≃L[ℝ] Space n) (k : ℕ) (u : ℝ → ℝ),
      0 < k ∧ AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (L (Pi.single i t)) = t ^ k * u t := by
  classical
  obtain ⟨v, hv, hvne⟩ := AnalyticAt.exists_nonzeroLine hf hne
  have hv0 : v ≠ 0 := by
    intro h
    apply hvne
    exact Filter.Eventually.of_forall fun t => by simp [h, hf0]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨k, u, hu, hu0, hfactor⟩ :=
    hv.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hvne
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    have h0 : f 0 = u 0 := by simpa [hk0] using hfactor.self_of_nhds
    exact hu0 (h0.symm.trans hf0)
  refine ⟨i, lineCoordinates i v hi, k, u, hk, hu, hu0, ?_⟩
  filter_upwards [hfactor] with t ht
  simpa only [lineCoordinates_axis, sub_zero, smul_eq_mul] using ht

end Hilbert16.Preparation
