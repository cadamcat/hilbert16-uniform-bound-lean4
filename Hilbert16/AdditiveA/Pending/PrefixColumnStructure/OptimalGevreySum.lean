import Hilbert16.AdditiveA.PrefixShifts
/-! # Uniform bounds for optimal Gevrey polynomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- A single summand with index `r < J` has norm at most `G * (1/2)^r`, because
`r! ≤ r^r ≤ J^r` and `G * J * ‖z‖ ≤ 1/2`. -/
private lemma norm_optimalGevreySum_summand_le {J : ℕ} {G : ℝ} (hG : 0 ≤ G) (z : ℂ)
    (hsmall : G * (J : ℝ) * ‖z‖ ≤ 1 / 2) (c : ℂ) (r : ℕ) (hrJ : r < J)
    (hc : ‖c‖ ≤ G ^ (r + 1) * (r.factorial : ℝ)) :
    ‖c * z ^ r‖ ≤ G * (1 / 2 : ℝ) ^ r := by
  have hfac : (r.factorial : ℝ) ≤ (J : ℝ) ^ r := by
    have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
    have h2 : r ^ r ≤ J ^ r := Nat.pow_le_pow_left hrJ.le r
    exact_mod_cast h1.trans h2
  have hq0 : 0 ≤ G * (J : ℝ) * ‖z‖ :=
    mul_nonneg (mul_nonneg hG (Nat.cast_nonneg J)) (norm_nonneg z)
  have hpow : (G * (J : ℝ) * ‖z‖) ^ r ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_left₀ hq0 hsmall r
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖z‖ ^ r
      ≤ (G ^ (r + 1) * (r.factorial : ℝ)) * ‖z‖ ^ r :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) r)
    _ ≤ (G ^ (r + 1) * (J : ℝ) ^ r) * ‖z‖ ^ r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (pow_nonneg hG _))
          (pow_nonneg (norm_nonneg z) r)
    _ = G * (G * (J : ℝ) * ‖z‖) ^ r := by ring
    _ ≤ G * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow hG

/-- For `j < J`, use `j! ≤ j^j ≤ J^j` and the hypothesis to bound the
norm of the summand by `G * (1/2)^j`. The norm of the sum is bounded by
the sum of the norms, and the finite geometric sum of ratio `1/2` is at
most `2`. The case `J = 0` is immediate.
Source: `06-additive.tex:1209–1300`; `07-regular.tex:459–477`. -/
theorem norm_optimalGevreySum_le {J : ℕ} {G : ℝ} (hG : 0 ≤ G) (z : ℂ)
    (hsmall : G * (J : ℝ) * ‖z‖ ≤ 1 / 2) (coeff : ℕ → ℂ)
    (hcoeff : ∀ r : ℕ, r < J → ‖coeff r‖ ≤ G ^ (r + 1) * (r.factorial : ℝ)) :
    ‖∑ r ∈ Finset.range J, coeff r * z ^ r‖ ≤ 2 * G := by
  calc ‖∑ r ∈ Finset.range J, coeff r * z ^ r‖
      ≤ ∑ r ∈ Finset.range J, ‖coeff r * z ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range J, G * (1 / 2 : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro r hr
        have hrJ : r < J := Finset.mem_range.mp hr
        exact norm_optimalGevreySum_summand_le hG z hsmall (coeff r) r hrJ (hcoeff r hrJ)
    _ = G * ∑ r ∈ Finset.range J, (1 / 2 : ℝ) ^ r := by rw [Finset.mul_sum]
    _ ≤ G * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) hG
    _ = 2 * G := by ring

end Hilbert16.AdditiveA
