import Hilbert16.CleanRoom.SchurBlockInverse
import Hilbert16.EliminationNumerics.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.EliminationNumerics.ReplayMap
/-! # The record derivative at fixed lower physical output -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open ContinuousLinearMap Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The compensating tangent to a variation of the last independent
coordinate. Only the lower Jacobian is inverted.
Source: `05-elimination.tex:333–345,367–381`. -/
def scheduledCompensation (Y : E × ℝ →L[ℝ] E) : E × ℝ :=
  (-(Y ∘L inl ℝ E ℝ).inverse (Y (0, 1)), 1)

theorem scheduled_compensates (Y : E × ℝ →L[ℝ] E)
    (inv : (Y ∘L inl ℝ E ℝ).IsInvertible) :
    Y (scheduledCompensation Y) = 0 := by
  let A := Y ∘L inl ℝ E ℝ
  have split : scheduledCompensation Y = (0, 1) - inl ℝ E ℝ (A.inverse (Y (0, 1))) := by
    ext <;> simp [scheduledCompensation, A]
  rw [split, map_sub]
  exact sub_eq_zero.mpr (inv.self_apply_inverse _).symm

theorem scheduled_compensation_bound (Y : E × ℝ →L[ℝ] E) {L B : ℝ}
    (inv : ‖(Y ∘L inl ℝ E ℝ).inverse‖ ≤ L) (bound : ‖Y (0, 1)‖ ≤ B) :
    ‖scheduledCompensation Y‖ ≤ 1 + L * B := by
  have pos := (norm_nonneg _).trans inv
  have nonneg := (norm_nonneg _).trans bound
  rw [scheduledCompensation, Prod.norm_def, norm_neg, norm_one]
  refine max_le ?_ (le_add_of_nonneg_right (by positivity))
  exact (((Y ∘L inl ℝ E ℝ).inverse.le_of_opNorm_le inv _).trans
    (mul_le_mul_of_nonneg_left bound pos)).trans (le_add_of_nonneg_left zero_le_one)

/-- The change of the inverse-record column is bounded by the
error in both completed forward derivatives, multiplied by the
lower inverse and the size of the compensating tangent.
Source: `05-elimination.tex:333–347,367–381`. -/
theorem scheduled_record_column_difference
    (Y Z : E × ℝ →L[ℝ] E) (R S : E × ℝ →L[ℝ] G)
    (old : (Y ∘L inl ℝ E ℝ).IsInvertible) (lifted : (Z ∘L inl ℝ E ℝ).IsInvertible)
    {δ L C : ℝ} (inv : ‖(Y ∘L inl ℝ E ℝ).inverse‖ ≤ L) (records : ‖R‖ ≤ C)
    (near : ∀ v, ‖Z v - Y v‖ ≤ δ * ‖v‖) (close : ∀ v, ‖S v - R v‖ ≤ δ * ‖v‖) :
    ‖S (scheduledCompensation Z) - R (scheduledCompensation Y)‖ ≤
      δ * (1 + C * L) * ‖scheduledCompensation Z‖ := by
  let A := Y ∘L inl ℝ E ℝ
  let v := scheduledCompensation Z
  let u := scheduledCompensation Y
  have eq : inl ℝ E ℝ (v.1-u.1) = v-u := by
    apply Prod.ext
    · rfl
    · simp [v, u, scheduledCompensation]
  have small : ‖A (v.1-u.1)‖ ≤ δ * ‖v‖ := by
    change ‖Y (inl ℝ E ℝ (v.1-u.1))‖ ≤ _
    rw [eq, map_sub, scheduled_compensates Y old, sub_zero]
    have h := near v
    rw [show Z v = 0 from scheduled_compensates Z lifted, zero_sub, norm_neg] at h
    exact h
  have diff : ‖v-u‖ ≤ L * (δ * ‖v‖) := by
    rw [← eq, inl_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have bound := A.inverse.le_of_opNorm_le inv (A (v.1-u.1))
    rw [old.inverse_apply_self] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left small ((norm_nonneg _).trans inv))
  calc
    ‖S v - R u‖ ≤ ‖S v - R v‖ + ‖R v - R u‖ := by
      simpa only [dist_eq_norm] using dist_triangle (S v) (R v) (R u)
    _ ≤ δ * ‖v‖ + C * (L * (δ * ‖v‖)) := by
      rw [← map_sub]
      exact add_le_add (close v) (R.le_of_opNorm_le_of_le records diff)
    _ = _ := by change _ = δ * (1 + C * L) * ‖v‖; ring

end Hilbert16.CleanRoom.Route
