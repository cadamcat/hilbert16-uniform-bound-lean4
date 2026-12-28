import Hilbert16.CleanRoom.CenterExpansion
/-! # The choices of precision in a negligible thickness -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology

/-- At sufficiently small displacement the linear term in the
derivative coordinate absorbs the quadratic remainder. This uses
only the derivative at the center.
Source: `05-elimination.tex:719–724,766–780,878–889`. -/
theorem displacement_bound {h w g c B : ℝ} (pos : 0 < c)
    (nonzero : c ≤ |g|) (small : 2 * B * |h| ≤ c)
    (linear : |w - g * h| ≤ B * |h| ^ 2) :
    |h| ≤ 2 * |w| / c := by
  have prod : |g| * |h| ≤ |w| + B * |h| ^ 2 := by
    rw [← abs_mul]
    calc
      |g * h| = |w - (w - g * h)| := by rw [sub_sub_cancel]
      _ ≤ |w| + |w - g * h| := abs_sub _ _
      _ ≤ _ := add_le_add_right linear _
  apply (le_div_iff₀ pos).mpr
  nlinarith [mul_le_mul_of_nonneg_right nonzero (abs_nonneg h),
    mul_le_mul_of_nonneg_right small (abs_nonneg h)]

/-- One spare floor power suffices for the transverse displacement
and the value at the derivative center. The powers depend only
on the field tolerance. The smallness threshold may depend on
the actual finite family member.
Source: `05-elimination.tex:878–895,943–950`. -/
theorem thickness_bound {x y h w g r c B L K : ℝ} (M : ℕ)
    (positive : 0 < r) (pos : 0 < c) (nonzero : c ≤ |g|)
    (l : 0 ≤ L) (small : 2 * B * |h| ≤ c) (linear : |w - g * h| ≤ B * |h| ^ 2)
    (center : |y| ≤ r ^ (M+1)) (change : |x - y| ≤ L * |h|)
    (thickness : |w| ≤ K * r ^ (M+1)) (slack : (1 + L * (2 * K / c)) * r ≤ 1) :
    |x| ≤ r ^ M := by
  have size := displacement_bound pos nonzero small linear
  have bound : |h| ≤ (2 * K / c) * r ^ (M+1) := by
    refine size.trans ?_
    rw [div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right (by gcongr) pos.le
  calc
    |x| = |(x-y)+y| := by rw [sub_add_cancel]
    _ ≤ |x-y| + |y| := abs_add_le _ _
    _ ≤ L * ((2 * K / c) * r ^ (M+1)) + r ^ (M+1) :=
      add_le_add (change.trans (mul_le_mul_of_nonneg_left bound l)) center
    _ = ((1 + L * (2 * K / c)) * r) * r ^ M := by rw [pow_succ]; ring
    _ ≤ r ^ M := mul_le_of_le_one_left (pow_pos positive _).le slack

#print axioms displacement_bound
#print axioms thickness_bound

end Hilbert16.CleanRoom
