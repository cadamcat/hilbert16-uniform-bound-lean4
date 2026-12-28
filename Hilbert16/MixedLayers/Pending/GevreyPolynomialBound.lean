import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma gevrey_sum_range_pow_le_one_add_pow (t : ℝ) (ht : 0 ≤ t) :
    ∀ J : ℕ, (∑ q ∈ Finset.range (J + 1), t ^ q) ≤ (1 + t) ^ J := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Finset.sum_range_succ]
      have ht_le : t ≤ 1 + t := by linarith
      have hpow : t ^ J ≤ (1 + t) ^ J :=
        pow_le_pow_left₀ ht ht_le J
      calc
        (∑ q ∈ Finset.range (J + 1), t ^ q) + t ^ (J + 1)
            ≤ (1 + t) ^ J + t ^ (J + 1) := add_le_add ih le_rfl
        _ ≤ (1 + t) ^ (J + 1) := by
          calc
            (1 + t) ^ J + t ^ (J + 1)
                = (1 + t) ^ J + t ^ J * t := by rw [pow_succ]
            _ ≤ (1 + t) ^ J + (1 + t) ^ J * t :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow ht)
            _ = (1 + t) ^ (J + 1) := by rw [pow_succ]; ring

/-- Source: `08-mixed.tex:737–768`.

Bound the norm of the finite sum by C*sum_{q<=J}t^q, t=norm(h)/R. The binomial expansion of(1+t)^J dominates this sum since every binomial coefficient at q<=J is at least1. Alternatively induct J with(1+t)^(J+1)>=(1+t)^J+t^(J+1).
Constants: exact finite-polynomial bound C*(1+t)^J, valid outside the analytic disk too. -/
theorem gevrey_polynomial_bound (f : ℂ → ℂ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hcoeff : ∀ q, ‖gevreyTaylorCoefficient f q‖ ≤ C / R ^ q) : ∀ J h,
    ‖gevreyTaylorPolynomial f J h‖ ≤ C * (1 + ‖h‖ / R) ^ J := by
  intro J h
  rw [gevreyTaylorPolynomial]
  calc
    ‖∑ q ∈ Finset.range (J + 1), gevreyTaylorCoefficient f q * h ^ q‖ ≤
        ∑ q ∈ Finset.range (J + 1), ‖gevreyTaylorCoefficient f q * h ^ q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.range (J + 1), C * (‖h‖ / R) ^ q := by
      apply Finset.sum_le_sum
      intro q hq
      rw [norm_mul, norm_pow]
      calc
        ‖gevreyTaylorCoefficient f q‖ * ‖h‖ ^ q ≤ (C / R ^ q) * ‖h‖ ^ q :=
          mul_le_mul_of_nonneg_right (hcoeff q) (pow_nonneg (norm_nonneg h) q)
        _ = C * (‖h‖ / R) ^ q := by rw [div_pow]; ring
    _ = C * ∑ q ∈ Finset.range (J + 1), (‖h‖ / R) ^ q := by rw [← Finset.mul_sum]
    _ ≤ C * (1 + ‖h‖ / R) ^ J := by
      apply mul_le_mul_of_nonneg_left
        (gevrey_sum_range_pow_le_one_add_pow (‖h‖ / R) (div_nonneg (norm_nonneg h) hR.le) J)
        hC

end Hilbert16.MixedLayers
