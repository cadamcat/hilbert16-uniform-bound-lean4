import Hilbert16.EliminationCenterPackages.Pending.TaylorBound
/-! # The uniform Taylor bound from the scaled lower coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter
open Set Hilbert16.EliminationCenterPackages

/-- The uniform lower coefficient bounds and the uniform bound
of the top derivative on the ordinary segment imply the bound
of the normalized scalar at any displacement of order the width. -/
theorem normalized_taylor_bound {f : ℝ → ℝ} {U : Set ℝ}
    (op : IsOpen U) (analytic : AnalyticOnNhd ℝ f U)
    (p : ℕ) (hp : 0 < p) {z x σ B K : ℝ}
    (pos : 0 < σ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (segment : uIcc z x ⊆ U) (step : |x-z| ≤ B*σ)
    (lower : ∀ q < p, |iteratedDeriv q f z| ≤ K*σ^(p-q))
    (top : ∀ t ∈ uIcc z x, |iteratedDeriv p f t| ≤ K) :
    |f x / σ^p| ≤ K * (∑ q ∈ Finset.range (p+1), B^q) := by
  let poly := ∑ q ∈ Finset.range p, iteratedDeriv q f z * (x-z)^q / (q.factorial : ℝ)
  have degree : p-1+1=p := by omega
  have err := taylor_bound_uIcc op analytic (p-1) segment (by rw [degree]; exact top)
  rw [degree] at err
  change |f x-poly| ≤ K * |x-z|^p / ((p-1).factorial : ℝ) at err
  have factorial (q : ℕ) : (1:ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
  have errB : |f x-poly| ≤ K * B^p * σ^p := calc
    _ ≤ K * |x-z|^p := err.trans (div_le_self (by positivity) (factorial _))
    _ ≤ K * (B*σ)^p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) step _) hK
    _ = _ := by rw [mul_pow,mul_assoc]
  have term (q : ℕ) (hq : q ∈ Finset.range p) :
      |iteratedDeriv q f z * (x-z)^q / (q.factorial : ℝ)| ≤ K * B^q * σ^p := by
    have qlt := Finset.mem_range.mp hq
    rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (q.factorial:ℝ))]
    calc
      _ ≤ |iteratedDeriv q f z| * |x-z|^q := div_le_self (by positivity) (factorial _)
      _ ≤ (K * σ^(p-q)) * (B*σ)^q :=
        mul_le_mul (lower q qlt) (pow_le_pow_left₀ (abs_nonneg _) step _) (by positivity) (by positivity)
      _ = K * B^q * σ^p := by
        rw [mul_pow]
        calc _ = K * B^q * (σ^(p-q) * σ^q) := by ring
          _ = _ := by rw [← pow_add,Nat.sub_add_cancel qlt.le]
  have polyB : |poly| ≤ ∑ q ∈ Finset.range p, K * B^q * σ^p :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum term)
  rw [abs_div,abs_of_pos (pow_pos pos _),div_le_iff₀ (pow_pos pos _)]
  calc
    |f x| = |(f x-poly)+poly| := by rw [sub_add_cancel]
    _ ≤ |f x-poly|+|poly| := abs_add_le _ _
    _ ≤ K * B^p * σ^p + ∑ q ∈ Finset.range p, K * B^q * σ^p :=
      add_le_add errB polyB
    _ = K * (∑ q ∈ Finset.range (p+1), B^q) * σ^p := by
      rw [Finset.sum_range_succ,← Finset.sum_mul,← Finset.mul_sum]
      ring

#print axioms normalized_taylor_bound

end Hilbert16.CleanRoom.VisibleCenter
