import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.EliminationCenterPackages.Pending.TaylorBound
/-! # Uniform Taylor bounds at a promoted physical width

The lower derivatives on a center are bounded by the appropriate
powers of the width. The order immediately below the regular
derivative is zero. A bounded top derivative along the physical
ordinary line supplies a uniform bound after division by the
promoted width to the order of the field.
Source: `05-elimination.tex:766–790,847–868`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Set Hilbert16.EliminationCenterPackages

/-- The uniform version of the Taylor estimate. Its constant depends
only on the order, lower-term bound, physical displacement bound and
top derivative bound, so it works throughout a fixed room. -/
theorem uniform_promoted_taylor_bound {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℝ} {U : Set ℝ} (op : IsOpen U) (analytic : AnalyticOnNhd ℝ f U)
    {z x ρ A B K : ℝ} (positive : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (segment : uIcc z x ⊆ U) (displacement : |x-z| ≤ A*ρ)
    (lower : ∀ j < m, |iteratedDeriv j f z| ≤ B * ρ^(m-j))
    (top : ∀ t ∈ uIcc z x, |iteratedDeriv m f t| ≤ K) :
    |f x| ≤ ((∑ j ∈ Finset.range m, B*A^j) + K*A^m) * ρ^m := by
  have length : m-1+1 = m := by omega
  have error := taylor_bound_uIcc op analytic (m-1) segment (by rwa [length])
  rw [length] at error
  let T := ∑ j ∈ Finset.range m, iteratedDeriv j f z * (x-z)^j / (j.factorial : ℝ)
  change |f x - T| ≤ K * |x-z|^m / ((m-1).factorial : ℝ) at error
  have fact (j : ℕ) : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have rest : |f x-T| ≤ K*A^m*ρ^m := by
    calc |f x-T| ≤ K * |x-z|^m / ((m-1).factorial : ℝ) := error
      _ ≤ K * |x-z|^m := div_le_self (by positivity) (fact _)
      _ ≤ K * (A*ρ)^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) displacement _) hK
      _ = K*A^m*ρ^m := by rw [mul_pow,mul_assoc]
  have finite : |T| ≤ (∑ j ∈ Finset.range m, B*A^j)*ρ^m := by
    unfold T
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    have jlt := Finset.mem_range.mp hj
    rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ))]
    calc |iteratedDeriv j f z| * |x-z|^j / (j.factorial : ℝ) ≤
        |iteratedDeriv j f z| * |x-z|^j := div_le_self (by positivity) (fact _)
      _ ≤ (B * ρ^(m-j)) * (A*ρ)^j := mul_le_mul (lower j jlt)
          (pow_le_pow_left₀ (abs_nonneg _) displacement _) (by positivity) (by positivity)
      _ = (B*A^j)*ρ^m := by
        have power : ρ^(m-j)*ρ^j = ρ^m := by
          rw [← pow_add,show m-j+j = m by omega]
        rw [mul_pow,← power]
        ring
  calc |f x| = |(f x-T)+T| := by rw [sub_add_cancel]
    _ ≤ |f x-T| + |T| := abs_add_le _ _
    _ ≤ K*A^m*ρ^m + (∑ j ∈ Finset.range m, B*A^j)*ρ^m := add_le_add rest finite
    _ = _ := by ring

#print axioms uniform_promoted_taylor_bound

end Hilbert16.CleanRoom.VisibleCenter
