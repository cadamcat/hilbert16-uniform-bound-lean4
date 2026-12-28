import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

/- Proof sketch. `((1 + s)/2)^r / r! ≤ exp ((1 + s)/2)` (`Real.pow_div_factorial_le_exp`, for
nonnegative argument), so `(1 + s)^r ≤ 2^r * r! * exp (1/2) * exp (s/2)`; multiply by
`exp (-(s/2))` (`Real.exp_add`, `Real.exp_neg`) and use `exp (1/2) ≤ 2`
(`Real.exp_one_lt_d9` and `exp (1/2)^2 = exp 1`). -/
/-- `e^(-s/2) (1 + s)^r ≤ 2^(r+1) r!` for `s ≥ 0`. -/
theorem exp_neg_half_mul_pow_le {s : ℝ} (hs : 0 ≤ s) (r : ℕ) :
    Real.exp (-(s / 2)) * (1 + s) ^ r ≤ 2 ^ (r + 1) * (r.factorial : ℝ) := by
  have hx : 0 ≤ (1 + s) / 2 := by positivity
  have hfact : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hpow := Real.pow_div_factorial_le_exp (x := (1 + s) / 2) hx r
  rw [div_le_iff₀ hfact] at hpow
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      convert (Real.exp_nat_mul (1 / 2) 2).symm using 1; norm_num
    have hpos := Real.exp_pos (1 / 2)
    exact le_of_lt (by nlinarith [Real.exp_one_lt_three])
  have hbase : 1 + s = (2 : ℝ) * ((1 + s) / 2) := by ring
  have hexp : Real.exp (-(s / 2)) * Real.exp ((1 + s) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-(s / 2)) * (1 + s) ^ r =
        Real.exp (-(s / 2)) * ((2 : ℝ) ^ r * ((1 + s) / 2) ^ r) := by
      congr 1
      conv_lhs => rw [hbase, mul_pow]
    _ ≤ Real.exp (-(s / 2)) *
        ((2 : ℝ) ^ r * (Real.exp ((1 + s) / 2) * (r.factorial : ℝ))) := by
      gcongr
    _ = (2 : ℝ) ^ r * ((r.factorial : ℝ) * Real.exp (1 / 2)) := by
      calc
        _ = (2 : ℝ) ^ r *
            ((Real.exp (-(s / 2)) * Real.exp ((1 + s) / 2)) * (r.factorial : ℝ)) := by ring
        _ = (2 : ℝ) ^ r * ((r.factorial : ℝ) * Real.exp (1 / 2)) := by
          rw [hexp]
          ring
    _ ≤ (2 : ℝ) ^ r * ((r.factorial : ℝ) * 2) := by
      gcongr
    _ = 2 ^ (r + 1) * (r.factorial : ℝ) := by
      rw [pow_succ]
      ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
