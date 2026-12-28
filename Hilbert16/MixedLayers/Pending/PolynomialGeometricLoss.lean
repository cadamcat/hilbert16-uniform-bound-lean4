import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:562–565,742–753`.

Use the already-proved geometric_moment_factorial_bound at eta=1/2. Its choose_spec bounds the sum, while its nonnegative summand at M=r is at most that sum. Multiply by2^r and simplify (1/2)^r*2^r=1. Constants: mixedPolynomialLoss q is exactly the chosen moment constant^(q+1)*q!, independent of r. -/
theorem polynomial_loss_le_geometric (q r : ℕ) :
    (1 + (r : ℝ)) ^ q ≤ mixedPolynomialLoss q * (2 : ℝ) ^ r := by
  let hmoment := geometric_moment_factorial_bound (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hsum := hmoment.choose_spec.2 q
  have hterm_nonneg : ∀ M : ℕ,
      0 ≤ (1 / 2 : ℝ) ^ M * (1 + (M : ℝ)) ^ q := by
    intro M
    positivity
  have hterm : (1 / 2 : ℝ) ^ r * (1 + (r : ℝ)) ^ q ≤
      ∑' M : ℕ, (1 / 2 : ℝ) ^ M * (1 + (M : ℝ)) ^ q :=
    hsum.1.le_tsum r (fun M _ => hterm_nonneg M)
  have hsum_bound : (∑' M : ℕ, (1 / 2 : ℝ) ^ M * (1 + (M : ℝ)) ^ q) ≤
      mixedPolynomialMomentScale ^ (q + 1) * (q.factorial : ℝ) := by
    simpa [mixedPolynomialMomentScale] using hsum.2
  have hscaled := mul_le_mul_of_nonneg_right (hterm.trans hsum_bound)
    (pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) r)
  have hpow : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (1 + (r : ℝ)) ^ q =
        ((1 / 2 : ℝ) ^ r * (1 + (r : ℝ)) ^ q) * (2 : ℝ) ^ r := by
      calc
        _ = (1 + (r : ℝ)) ^ q * 1 := by rw [mul_one]
        _ = (1 + (r : ℝ)) ^ q * ((1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r) := by rw [hpow]
        _ = _ := by ring
    _ ≤ (mixedPolynomialMomentScale ^ (q + 1) * (q.factorial : ℝ)) * (2 : ℝ) ^ r := hscaled
    _ = mixedPolynomialLoss q * (2 : ℝ) ^ r := by rw [mixedPolynomialLoss]

end Hilbert16.MixedLayers
