import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Apply geometric_moment_factorial_bound to eta=(r:Real)/(R:Real) and moment1. Each nonnegative term is at most its sum, so d*eta^d has a finite uniform bound. Multiply by R^d and transfer to NNReal/ENNReal. This is a scalar coefficient-weight estimate; no summation over fast indices occurs.
Constants: K depends only on the two fixed positive radii r<R; it is independent of d and all series. -/
theorem degree_weight_radius_loss {r R : ℝ≥0} (hr : 0 < r) (hrR : r < R) :
    ∃ K : ℝ≥0, ∀ d : ℕ,
      (d : ℝ≥0∞) * (r : ℝ≥0∞) ^ d ≤ (K : ℝ≥0∞) * (R : ℝ≥0∞) ^ d := by
  have hR : 0 < R := lt_trans hr hrR
  let eta : ℝ := (r : ℝ) / (R : ℝ)
  have heta : 0 < eta := by
    dsimp [eta]
    exact div_pos (by exact_mod_cast hr) (by exact_mod_cast hR)
  have heta1 : eta < 1 := by
    dsimp [eta]
    rw [div_lt_one₀ (by exact_mod_cast hR)]
    exact_mod_cast hrR
  obtain ⟨C, hCpos, hC⟩ := geometric_moment_factorial_bound eta heta heta1
  have hdegree : ∀ d : ℕ, (d : ℝ) * eta ^ d ≤ C ^ 2 := by
    intro d
    have hseries := (hC 1).1
    have hterm := hseries.le_tsum d (fun n _ =>
      mul_nonneg (pow_nonneg heta.le n) (pow_nonneg (by positivity) 1))
    have hsum := (hC 1).2
    calc
      (d : ℝ) * eta ^ d ≤ (1 + (d : ℝ)) * eta ^ d :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg heta.le d)
      _ = eta ^ d * (1 + (d : ℝ)) := by ring
      _ ≤ ∑' n : ℕ, eta ^ n * (1 + (n : ℝ)) := by
        simpa only [pow_one] using hterm
      _ ≤ C ^ (1 + 1) * (Nat.factorial 1 : ℝ) := by
        simpa only [pow_one] using hsum
      _ = C ^ 2 := by norm_num
  let rho : ℝ≥0 := r / R
  let K : ℝ≥0 := ⟨C ^ 2, sq_nonneg C⟩
  have hrhoR : rho * R = r := by
    dsimp [rho]
    exact div_mul_cancel₀ r (ne_of_gt hR)
  have hrhoReal : (rho : ℝ) = eta := by
    simp [rho, eta, NNReal.coe_div]
  have hdegreeNN : ∀ d : ℕ, (d : ℝ≥0) * rho ^ d ≤ K := by
    intro d
    apply NNReal.coe_le_coe.mp
    change (d : ℝ) * (rho : ℝ) ^ d ≤ C ^ 2
    rw [hrhoReal]
    exact hdegree d
  refine ⟨K, ?_⟩
  intro d
  have hNN : (d : ℝ≥0) * r ^ d ≤ K * R ^ d := by
    calc
      (d : ℝ≥0) * r ^ d = (d : ℝ≥0) * (rho * R) ^ d := by rw [hrhoR]
      _ = ((d : ℝ≥0) * rho ^ d) * R ^ d := by rw [mul_pow]; ring
      _ ≤ K * R ^ d :=
        mul_le_mul_of_nonneg_right (hdegreeNN d) (pow_nonneg (le_of_lt hR) d)
  have hENN : (((d : ℝ≥0) * r ^ d : ℝ≥0) : ℝ≥0∞) ≤
      (((K * R ^ d : ℝ≥0) : ℝ≥0∞)) := ENNReal.coe_le_coe.mpr hNN
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast] using hENN

end Hilbert16.MixedLayers
