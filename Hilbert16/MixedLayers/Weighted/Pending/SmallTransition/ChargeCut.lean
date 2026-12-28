import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# The main-charge cut below a depth, off the lattice `ℤ / q`
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Put `c := ⌈q N⌉₊` (`1 ≤ c` since `0 < q N`, `Nat.one_le_ceil_iff`/`Nat.ceil_pos`), so
`q A₀ = c - t` with `c - 1 < c - t < c` (`0 < t ≤ 1/2`) and `q N ≤ c < q N + 1` (`Nat.le_ceil`, `Nat.ceil_lt_add_one`).
(1) `0 < A₀`: `c - t ≥ 1/2`. (2) `N - t/q ≤ A₀`: `q N - t ≤ c - t`. (3) `⌈q A₀⌉₊ = c`: `Nat.ceil_eq_iff` with
`c - 1 < c - t ≤ c`. (4) For `z : ℤ`: `z/q < A₀ ↔ (z : ℝ) < c - t ↔ z ≤ c - 1 ↔ z < c ↔ (z : ℝ) < q N` (integers `z`; for `z < 0` all
hold since `0 < q N`; for `z = n : ℕ` use `Nat.lt_ceil`); divide by `q > 0` (`div_lt_div_iff_of_pos_right`). (5) `t/q ≤ |z/q - A₀|`:
`|z - (c - t)| ≥ t` since `z ≤ c - 1` gives `c - t - z ≥ 1 - t ≥ t` and `z ≥ c` gives `z - c + t ≥ t`; divide by `q`. -/
/-- The cut `A₀ = (⌈q N⌉₊ - t)/q` of a positive depth `N`: positive, within `t/q` below `N`, with the same lattice
points below it as `N` and at distance `t/q` from the lattice, and with `⌈q A₀⌉₊ = ⌈q N⌉₊` columns below it. -/
theorem chargeCut_spec (q : ℕ) (hq : 0 < q) {N t A₀ : ℝ} (hN : 0 < N) (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hA₀ : A₀ = ((⌈(q : ℝ) * N⌉₊ : ℝ) - t) / q) :
    0 < A₀ ∧ N - t / q ≤ A₀ ∧ ⌈(q : ℝ) * A₀⌉₊ = ⌈(q : ℝ) * N⌉₊ ∧
      ∀ z : ℤ, ((z : ℝ) / q < A₀ ↔ (z : ℝ) / q < N) ∧ t / q ≤ |(z : ℝ) / q - A₀| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hqN : (0 : ℝ) < (q : ℝ) * N := mul_pos hqpos hN
  set c : ℕ := ⌈(q : ℝ) * N⌉₊ with hc
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr hqN
  have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcge : (q : ℝ) * N ≤ (c : ℝ) := Nat.le_ceil _
  have hclt : (c : ℝ) < (q : ℝ) * N + 1 := Nat.ceil_lt_add_one hqN.le
  have ht1 : t < 1 := by linarith
  have hqA : (q : ℝ) * A₀ = (c : ℝ) - t := by
    rw [hA₀]
    field_simp
  have hint : ∀ z : ℤ, (z : ℝ) < (c : ℝ) → (z : ℝ) + 1 ≤ (c : ℝ) := by
    intro z h
    have h' : z < (c : ℤ) := by exact_mod_cast h
    have h'' : z + 1 ≤ (c : ℤ) := by omega
    exact_mod_cast h''
  have hfloor : ⌈(q : ℝ) * A₀⌉₊ = c := by
    rw [hqA, Nat.ceil_eq_iff (by omega)]
    refine ⟨?_, by linarith⟩
    rw [Nat.cast_sub hc1]
    push_cast
    linarith
  refine ⟨?_, ?_, hfloor, ?_⟩
  · rw [hA₀]
    refine div_pos ?_ hqpos
    linarith
  · rw [hA₀]
    have e : N - t / (q : ℝ) = ((q : ℝ) * N - t) / q := by
      field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hqpos).mpr (by linarith)
  · intro z
    have hAB : (z : ℝ) < (c : ℝ) - t ↔ (z : ℝ) < (q : ℝ) * N := by
      constructor
      · intro h
        have := hint z (by linarith)
        linarith
      · intro h
        have := hint z (by linarith)
        linarith
    constructor
    · have e1 : (z : ℝ) / q < A₀ ↔ (z : ℝ) < (c : ℝ) - t := by
        rw [hA₀, div_lt_div_iff_of_pos_right hqpos]
      have e2 : (z : ℝ) / q < N ↔ (z : ℝ) < (q : ℝ) * N := by
        rw [div_lt_iff₀ hqpos]
        constructor <;> intro h <;> linarith
      rw [e1, e2]
      exact hAB
    · rw [hA₀, ← sub_div, abs_div, abs_of_pos hqpos, div_le_div_iff_of_pos_right hqpos]
      rcases le_or_gt (c : ℝ) (z : ℝ) with h | h
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · have h1 := hint z h
        rw [abs_of_neg (by linarith)]
        linarith

end Hilbert16.MixedLayers
