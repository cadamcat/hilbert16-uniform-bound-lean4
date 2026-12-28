import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# The slope cut of a column, half a lattice step above the last retained slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Multiply by `q > 0`: `z/q < (M - σ + 1/2)/q ↔ (z : ℝ) < M - σ + 1/2 ↔ z + σ ≤ M` (integers: `z + σ ≤ M`
gives `z ≤ M - σ < M - σ + 1/2`; conversely `z < M - σ + 1/2` and `z + σ ∈ ℤ` give `z + σ < M + 1/2`, so
`z + σ ≤ M`; cast with `Int.cast_le`, `exact_mod_cast`). Distance: `|z/q - (M - σ + 1/2)/q| = |z + σ - M - 1/2| / q`
and `|k - 1/2| ≥ 1/2` for every integer `k = z + σ - M` (`k ≤ 0` or `k ≥ 1`). -/
/-- A slope `z/q` lies below the column cut `(M - σ + 1/2)/q` exactly when `z + σ ≤ M`, and it keeps the distance
`1/(2q)` from the cut. -/
theorem columnCut_spec (q : ℕ) (hq : 0 < q) (z : ℤ) (σ M : ℕ) :
    ((z : ℝ) / q < ((M : ℝ) - σ + 1 / 2) / q ↔ z + σ ≤ M) ∧
      1 / (2 * (q : ℝ)) ≤ |(z : ℝ) / q - ((M : ℝ) - σ + 1 / 2) / q| := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- `z - (M - σ + 1/2) = (z + σ - M) - 1/2` with `z + σ - M` an integer
  have hdiff : (z : ℝ) - ((M : ℝ) - σ + 1 / 2) = ((z + σ - M : ℤ) : ℝ) - 1 / 2 := by
    push_cast
    ring
  -- for an integer `n`: `n - 1/2 < 0` exactly when `n ≤ 0`
  have hlt : ∀ n : ℤ, (n : ℝ) - 1 / 2 < 0 ↔ n ≤ 0 := by
    intro n
    constructor
    · intro h
      have h1 : n < 1 := by
        by_contra hc
        have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (not_lt.mp hc)
        linarith
      omega
    · intro h
      have h2 : (n : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
  -- for an integer `n`: `|n - 1/2| ≥ 1/2`
  have habs : ∀ n : ℤ, (1 / 2 : ℝ) ≤ |(n : ℝ) - 1 / 2| := by
    intro n
    by_cases h : n ≤ 0
    · have h2 : (n : ℝ) ≤ 0 := by exact_mod_cast h
      have h3 : (n : ℝ) - 1 / 2 ≤ 0 := by linarith
      rw [abs_of_nonpos h3]
      linarith
    · have h2 : (1 : ℝ) ≤ (n : ℝ) := by
        have h4 : (1 : ℤ) ≤ n := by omega
        exact_mod_cast h4
      have h3 : 0 ≤ (n : ℝ) - 1 / 2 := by linarith
      rw [abs_of_nonneg h3]
      linarith
  have key : (z : ℝ) < (M : ℝ) - σ + 1 / 2 ↔ ((z + σ - M : ℤ) : ℝ) - 1 / 2 < 0 := by
    rw [← hdiff]
    constructor <;> intro h <;> linarith
  constructor
  · rw [div_lt_div_iff_of_pos_right hqr, key, hlt]
    constructor <;> intro h <;> omega
  · have e1 : (z : ℝ) / q - ((M : ℝ) - σ + 1 / 2) / q
        = (((z + σ - M : ℤ) : ℝ) - 1 / 2) / q := by
      rw [← hdiff]
      ring
    rw [e1, abs_div, abs_of_pos hqr, ← div_div]
    exact div_le_div_of_nonneg_right (habs _) hqr.le

end Hilbert16.MixedLayers
