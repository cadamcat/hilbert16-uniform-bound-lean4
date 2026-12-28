import Mathlib.Analysis.SpecificLimits.Basic
/-! # A finite derivative-geometric sum -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. The partial sums of the nonnegative series `∑ (m + 1) (1/2) ^ m` are at most its
sum `1 / (1 - 1/2) ^ 2 = 4` (`tsum_coe_mul_geometric_of_norm_lt_one` gives `∑ m x^m = x/(1-x)²`,
plus `∑ x ^ m = 1 / (1 - x)`; `sum_le_tsum` with summability). Or by induction:
`∑_{m < n} (m+1) / 2^m = 4 - (n+2) / 2^(n-1)`. -/
private lemma sum_succ_mul_half_pow_eq (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (1 / 2) ^ m = 4 - (2 * (n : ℝ) + 4) * (1 / 2) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- `∑_{m < n} (m + 1) / 2 ^ m ≤ 4`. -/
theorem sum_succ_mul_half_pow_le (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (1 / 2) ^ m ≤ 4 := by
  rw [sum_succ_mul_half_pow_eq]
  have : 0 ≤ (2 * (n : ℝ) + 4) * (1 / 2) ^ n := by positivity
  linarith

end Hilbert16.AdditiveA
