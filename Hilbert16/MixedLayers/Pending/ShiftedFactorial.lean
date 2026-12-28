import Hilbert16.MixedLayers.SmallChargeDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:742–753`.

Induct on q. Factorial_succ and q+d+1<=(d+1)*(q+1) turn the induction bound into the successor bound. All factors are nonnegative; d=0 and q=0 are included. Constants: a fixed shift of factorial order only increases the exponential base by d+1. -/
theorem factorial_add_le_factorial_mul_pow (q d : ℕ) :
    ((q + d).factorial : ℝ) ≤ (d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ) ^ q * (q.factorial : ℝ) := by
  have hNat : (q + d).factorial ≤ d.factorial * (d + 1) ^ q * q.factorial := by
    induction q with
    | zero => simp
    | succ q ih =>
        have hfactor : q + d + 1 ≤ (d + 1) * (q + 1) := by
          nlinarith [Nat.zero_le (d * q)]
        calc
          ((q + 1 + d).factorial) = (q + d + 1).factorial := by
            congr 1 <;> omega
          _ = (q + d + 1) * (q + d).factorial := by
            rw [Nat.factorial_succ]
          _ ≤ ((d + 1) * (q + 1)) * (q + d).factorial := by
            exact Nat.mul_le_mul_right _ hfactor
          _ ≤ ((d + 1) * (q + 1)) *
              (d.factorial * (d + 1) ^ q * q.factorial) := by
            exact Nat.mul_le_mul_left _ ih
          _ = d.factorial * (d + 1) ^ (q + 1) * (q + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ]
            ring
  exact_mod_cast hNat

end Hilbert16.MixedLayers
