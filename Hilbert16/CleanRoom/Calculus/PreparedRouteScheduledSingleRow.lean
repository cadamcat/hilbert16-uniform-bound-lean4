import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMatrixPower
/-! # The inverse when only one physical output varies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open ContinuousLinearMap Hilbert16.Blueprint

/-- Replacing one coordinate leaves the other physical rows
unchanged. Invert this last row at a loss of one width power.
The estimate also applies when the new parameter is a free input.
Source: `05-elimination.tex:103–135,184–218,710–729`. -/
theorem scheduled_one_row_inverse {n : ℕ} (L : Space n →L[ℝ] Space n) (z : Fin n)
    (fixed : ∀ v i, i ≠ z → L v i = v i)
    {c w : ℝ} (pos : 0 < c) (hw : 0 < w) (unit : w ≤ 1)
    (bound : c*w ≤ |L (Pi.single z 1) z|) :
    L.IsInvertible ∧ ‖L.inverse‖ ≤ (1 + c⁻¹ * (1 + ‖L‖)) * w⁻¹ := by
  let e : Space n := Pi.single z 1
  let a := L e z
  have ha : 0 < |a| := (mul_pos pos hw).trans_le bound
  have nz := abs_pos.mp ha
  let I := ContinuousLinearMap.id ℝ (Space n)
  let m := (ContinuousLinearMap.proj z : Space n →L[ℝ] ℝ) ∘L (I - L)
  let S := I + (a⁻¹ • m).smulRight e
  have read (x) : L x = x - m x • e := by
    funext j
    by_cases h : j = z
    · subst j
      change L x z = x z - (x z - L x z) * (Pi.single z 1 : Space n) z
      rw [Pi.single_eq_same, mul_one, sub_sub_cancel]
    simp only [Pi.sub_apply, Pi.smul_apply, e, Pi.single_eq_of_ne h, smul_zero, sub_zero, fixed x j h]
  have direct : L e = a • e := by
    funext j
    by_cases h : j = z
    · subst j
      rw [Pi.smul_apply, smul_eq_mul, show e z = 1 from Pi.single_eq_same _ _, mul_one]
    rw [fixed _ _ h, Pi.smul_apply, show e j = 0 from Pi.single_eq_of_ne h _, smul_zero]
  have right (x) : L (S x) = x := by
    change L (x + (a⁻¹ * m x) • e) = x
    rw [map_add, map_smul, direct, read x, smul_smul, mul_comm a⁻¹, mul_assoc,
      inv_mul_cancel₀ nz, mul_one, sub_add_cancel]
  have left (x) : S (L x) = x := by
    have eq : m (L x) = a * m x := by
      have h := read x
      calc
        _ = m (x - m x • e) := congrArg m h
        _ = m x - m x * (1-a) := by
          rw [map_sub, map_smul, smul_eq_mul]
          have he : m e = 1-a := by
            change e z - L e z = 1-a
            rw [show e z = 1 from Pi.single_eq_same _ _]
          rw [he]
        _ = _ := by ring
    change L x + (a⁻¹ * m (L x)) • e = x
    rw [eq, inv_mul_cancel_left₀ nz, read x, sub_add_cancel]
  let A := ContinuousLinearEquiv.equivOfInverse L S left right
  have eq : A.toContinuousLinearMap = L := rfl
  refine ⟨⟨A, eq⟩, ?_⟩
  have rev : L.inverse = S := (congrArg ContinuousLinearMap.inverse eq.symm).trans (inverse_equiv A)
  rw [rev]
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have estimate : |m x| ≤ (1+‖L‖)*‖x‖ := by
    rw [← Real.norm_eq_abs]
    change ‖(x - L x) z‖ ≤ _
    rw [add_mul, one_mul]
    exact (norm_le_pi_norm _ _).trans ((norm_sub_le _ _).trans (add_le_add le_rfl (L.le_opNorm _)))
  have inv : |a⁻¹| ≤ c⁻¹*w⁻¹ := by
    rw [abs_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos pos hw) bound
  change ‖x + (a⁻¹ * m x) • e‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, show ‖e‖ = 1 by simp [e, Pi.norm_single], mul_one, Real.norm_eq_abs, abs_mul]
  have le : ‖x‖ ≤ w⁻¹*‖x‖ := le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hw).mpr unit)
  exact (add_le_add le (mul_le_mul inv estimate (abs_nonneg _) (by positivity))).trans_eq (by ring)

#print axioms scheduled_one_row_inverse

end Hilbert16.CleanRoom.Route
