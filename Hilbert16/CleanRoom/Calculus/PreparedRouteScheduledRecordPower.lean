import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.EliminationNumerics.ReplayMap
/-! # Power estimates for the lower inverse and the record column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open ContinuousLinearMap Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]


variable [CompleteSpace E]

/-- The perturbed lower Jacobian is invertible before estimating
any transverse Schur complement. Only this lower block is used
in the following comparison.
Source: `05-elimination.tex:333–347,367–381`. -/
theorem scheduled_lower_inverse (Y Z : E × ℝ →L[ℝ] E)
    (A : E ≃L[ℝ] E) (eq : (A : E →L[ℝ] E) = Y ∘L inl ℝ E ℝ)
    {δ L : ℝ} (pos : 0 ≤ δ) (inv : ‖A.symm.toContinuousLinearMap‖ ≤ L)
    (near : ∀ v, ‖Z v - Y v‖ ≤ δ * ‖v‖) (small : L * δ ≤ 1/2) :
    ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = Z ∘L inl ℝ E ℝ ∧
      ‖B.symm.toContinuousLinearMap‖ ≤ 2 * L := by
  refine exists_equiv_of_near A _ inv ?_ small
  rw [eq]
  refine opNorm_le_bound _ pos fun v => ?_
  have h := near (v, 0)
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h
  exact h

private theorem pair_cost {w K : ℝ} (pos : 0 < w) (unit : w ≤ 1) (N : ℕ) :
    1 + K * (w^N)⁻¹ * (K * (w^N)⁻¹) ≤ (1+K^2) * (w^(N+N))⁻¹ := by
  have one : 1 ≤ (w^(N+N))⁻¹ := (one_le_inv₀ (pow_pos pos _)).mpr (pow_le_one₀ pos.le unit)
  calc
    _ ≤ (w^(N+N))⁻¹ + K * (w^N)⁻¹ * (K * (w^N)⁻¹) := add_le_add one le_rfl
    _ = _ := by rw [pow_add, mul_inv]; ring

/-- A common power for the lower inverse and the two forward
derivatives gives a fixed loss in the difference of the record
columns. The constants may depend on the chosen finite recipe.
Source: `05-elimination.tex:333–347,367–381`. -/
theorem scheduled_record_column_power (Y Z : E × ℝ →L[ℝ] E) (R S : E × ℝ →L[ℝ] G)
    (A : E ≃L[ℝ] E) (eq : (A : E →L[ℝ] E) = Y ∘L inl ℝ E ℝ)
    {w K : ℝ} (pos : 0 < w) (unit : w ≤ 1) (N accuracy : ℕ)
    (inv : ‖A.symm.toContinuousLinearMap‖ ≤ K * (w^N)⁻¹)
    (records : ‖R‖ ≤ K * (w^N)⁻¹) (direct : ‖Z (0, 1)‖ ≤ K * (w^N)⁻¹)
    (near : ∀ v, ‖Z v - Y v‖ ≤ w^(accuracy + 4*N) * ‖v‖)
    (close : ∀ v, ‖S v - R v‖ ≤ w^(accuracy + 4*N) * ‖v‖)
    (small : K * (w^N)⁻¹ * w^(accuracy + 4*N) ≤ 1/2) :
    (∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = Z ∘L inl ℝ E ℝ ∧
      ‖B.symm.toContinuousLinearMap‖ ≤ 2 * (K * (w^N)⁻¹)) ∧
    ‖S (scheduledCompensation Z) - R (scheduledCompensation Y)‖ ≤
      (1+K^2) * (2*(1+K^2)) * w^accuracy := by
  obtain ⟨B, eqB, bound⟩ := scheduled_lower_inverse Y Z A eq (pow_nonneg pos.le _) inv near small
  have old : (Y ∘L inl ℝ E ℝ).IsInvertible := by rw [← eq]; exact isInvertible_equiv
  have lifted : (Z ∘L inl ℝ E ℝ).IsInvertible := by rw [← eqB]; exact isInvertible_equiv
  have inv₁ : ‖(Y ∘L inl ℝ E ℝ).inverse‖ ≤ K * (w^N)⁻¹ := by
    rw [← eq, inverse_equiv]
    exact inv
  have inv₂ : ‖(Z ∘L inl ℝ E ℝ).inverse‖ ≤ 2 * (K * (w^N)⁻¹) := by
    rw [← eqB, inverse_equiv]
    exact bound
  refine ⟨⟨B, eqB, bound⟩, ?_⟩
  have cost := pair_cost (K := K) pos unit N
  have tangent : ‖scheduledCompensation Z‖ ≤ 2 * ((1+K^2) * (w^(N+N))⁻¹) := by
    have h := scheduled_compensation_bound Z inv₂ direct
    linarith
  refine (scheduled_record_column_difference Y Z R S old lifted inv₁ records near close).trans ?_
  calc
    _ ≤ w^(accuracy + 4*N) * ((1+K^2) * (w^(N+N))⁻¹) * (2 * ((1+K^2) * (w^(N+N))⁻¹)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left cost (by positivity)) tangent (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show accuracy + 4*N = accuracy + (N+N) + (N+N) by omega, pow_add, pow_add]
      field_simp [pos.ne']

#print axioms scheduled_lower_inverse
#print axioms scheduled_record_column_power

end Hilbert16.CleanRoom.Route
