import Hilbert16.CleanRoom.PrefixBounds
/-! # The fixed power cost of inverse-record comparison

The error in the actual tangent comparison is amplified by the
lower record derivative and the two inverse Jacobians. Their
losses were fixed before the request. Taking the lower accuracy
larger by their sum pays every requested precision. Source:
`05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- The three prescribed derivative losses are paid by one fixed
further power of the replay and lower inverse-record accuracy. -/
theorem inverse_record_power_cost {w A B C D : ℝ} {a s l m n : ℕ}
    (positive : 0 < w) (unit : w ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (depth : a+l+m+n ≤ s) :
    A*w^s + B*w^s * (1 + C*(w^l)⁻¹ * C*(w^m)⁻¹) * (D*(w^n)⁻¹) ≤
      (A+B*(1+C*C)*D)*w^a := by
  have p : 0 < w^(l+m) := pow_pos positive _
  have one : 1 ≤ (w^(l+m))⁻¹ := (one_le_inv₀ p).mpr (pow_le_one₀ positive.le unit)
  have combined : 1 + C*(w^l)⁻¹*C*(w^m)⁻¹ ≤ (1+C*C)*(w^(l+m))⁻¹ := by
    rw [pow_add,mul_inv]
    have expanded : 1 + C*(w^l)⁻¹*C*(w^m)⁻¹ = 1 + C*C*((w^l)⁻¹*(w^m)⁻¹) := by ring
    rw [expanded,add_mul,one_mul]
    exact add_le_add (by rwa [pow_add,mul_inv] at one) le_rfl
  have power : w^s ≤ w^(a+l+m+n) := pow_le_pow_of_le_one positive.le unit depth
  have base : A*w^s ≤ A*w^a := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one positive.le unit (by omega)) hA
  have main : B*w^s * (1 + C*(w^l)⁻¹*C*(w^m)⁻¹) * (D*(w^n)⁻¹) ≤
      B*(1+C*C)*D*w^a := by
    calc
      _ ≤ B*w^s * ((1+C*C)*(w^(l+m))⁻¹) * (D*(w^n)⁻¹) := by gcongr
      _ ≤ B*w^(a+l+m+n) * ((1+C*C)*(w^(l+m))⁻¹) * (D*(w^n)⁻¹) := by gcongr
      _ = _ := by
        rw [show a+l+m+n = a+(l+m)+n by omega,pow_add,pow_add]
        field_simp [ne_of_gt positive]
        <;> ring
  exact (add_le_add base main).trans_eq (by ring)

#print axioms inverse_record_power_cost

end Hilbert16.CleanRoom
