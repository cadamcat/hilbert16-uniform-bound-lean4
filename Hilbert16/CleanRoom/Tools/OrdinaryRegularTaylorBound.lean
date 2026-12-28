import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.CleanRoom.Tools.OrdinaryTaylorBound
/-! # The uniform bound using the regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter
open Set

/-- A nonzero top derivative at the center converts the bound
on the regular derivative coordinate into a bound on the actual
transverse displacement. The constants are independent of the width. -/
theorem regular_displacement_bound {f : ℝ → ℝ} {U : Set ℝ}
    (op : IsOpen U) (analytic : AnalyticOnNhd ℝ f U)
    (p : ℕ) (hp : 1 < p) {z x σ B K α : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B) (hK : 0 < K) (hα : 0 < α)
    (segment : uIcc z x ⊆ U) (zero : iteratedDeriv (p-1) f z = 0)
    (top : α ≤ |iteratedDeriv p f z|)
    (size : |iteratedDeriv (p-1) f x| ≤ B*σ)
    (near : K * |x-z| ≤ α/2)
    (higher : ∀ t ∈ uIcc z x, |iteratedDeriv (p+1) f t| ≤ K) :
    |x-z| ≤ (2*B/α)*σ := by
  have err := derivative_remainder op analytic hp segment zero higher
  have lower : α * |x-z| ≤ B*σ + K*|x-z|^2 := calc
    _ ≤ |iteratedDeriv p f z * (x-z)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right top (abs_nonneg _)
    _ = |iteratedDeriv (p-1) f x -
          (iteratedDeriv (p-1) f x - iteratedDeriv p f z*(x-z))| := by
      rw [sub_sub_cancel]
    _ ≤ |iteratedDeriv (p-1) f x| +
          |iteratedDeriv (p-1) f x - iteratedDeriv p f z*(x-z)| := by
            rw [sub_eq_add_neg]
            simpa only [abs_neg] using abs_add_le (iteratedDeriv (p-1) f x)
              (-(iteratedDeriv (p-1) f x - iteratedDeriv p f z*(x-z)))
    _ ≤ _ := add_le_add size err
  have remainder : K*|x-z|^2 ≤ (α/2)*|x-z| := by
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right near (abs_nonneg _)
  have pay : |x-z| * α ≤ 2*B*σ := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hα]
  exact pay

theorem normalized_regular_taylor_bound {f : ℝ → ℝ} {U : Set ℝ}
    (op : IsOpen U) (analytic : AnalyticOnNhd ℝ f U)
    (p : ℕ) (hp : 1 < p) {z x σ B K α : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B) (hK : 0 < K) (hα : 0 < α)
    (segment : uIcc z x ⊆ U) (zero : iteratedDeriv (p-1) f z = 0)
    (top : α ≤ |iteratedDeriv p f z|)
    (size : |iteratedDeriv (p-1) f x| ≤ B*σ)
    (near : K * |x-z| ≤ α/2)
    (lower : ∀ q < p-1, |iteratedDeriv q f z| ≤ K*σ^(p-q))
    (topBound : ∀ t ∈ uIcc z x, |iteratedDeriv p f t| ≤ K)
    (higher : ∀ t ∈ uIcc z x, |iteratedDeriv (p+1) f t| ≤ K) :
    |f x / σ^p| ≤ K * (∑ q ∈ Finset.range (p+1), (2*B/α)^q) := by
  refine normalized_taylor_bound op analytic p (by omega) hσ (by positivity) hK.le segment
    (regular_displacement_bound op analytic p hp hσ hB hK hα segment zero top size near higher) ?_ topBound
  intro q hq
  by_cases lt : q < p-1
  · exact lower q lt
  · have eq : q=p-1 := by omega
    rw [eq,zero,abs_zero]
    positivity

#print axioms regular_displacement_bound
#print axioms normalized_regular_taylor_bound

end Hilbert16.CleanRoom.VisibleCenter
