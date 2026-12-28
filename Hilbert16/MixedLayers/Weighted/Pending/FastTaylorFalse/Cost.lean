import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section

namespace Hilbert16.MixedLayers

/-- Fixed meromorphic powers and Cauchy losses are bounded by a common power of `W/δ`. Put
`R = 1 + 2*W + 8*δ⁻¹`. Since `W ≥ 1` and `0 < δ ≤ 1`, one has `1 ≤ R ≤ 11*W*δ⁻¹`.
First bound `B*R^p+D` by `(B+D)*R^p`, then combine powers. The reciprocal Cauchy radius
contributes `c⁻q * W^q * δ⁻q`. A witness is
`C*A*(B+D)^degree * 11^(p*(degree+1)) * c⁻¹^q`. All rearrangements are field and power identities.
Source: `08-mixed.tex:553–570,646–675,1299–1303`. -/
theorem fastTaylorFalse_absorb (C A B D c : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c)
    (p degree q : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ W δ : ℝ, 1 ≤ W → 0 < δ → δ ≤ 1 →
      C * (A * (1 + 2 * W + 8 * δ⁻¹) ^ p) *
          (B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D) ^ degree / (c * δ / W) ^ q ≤
        M₀ * W ^ (p * (degree + 1) + q) * δ⁻¹ ^ (p * (degree + 1) + q) := by
  refine ⟨C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q, ?_, ?_⟩
  · have hBD : 0 ≤ B + D := add_nonneg hB hD
    have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hA) (pow_nonneg hBD _))
      (pow_nonneg (by norm_num) _)) (pow_nonneg hc' _)
  intro W δ hW hδ hδ1
  have hW0 : 0 < W := by linarith
  have hW0' : W ≠ 0 := hW0.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hinv0 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hδinv1 : 1 ≤ δ⁻¹ := by
    have h1 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0
    nlinarith [mul_nonneg hinv0 (sub_nonneg.mpr hδ1)]
  have hK1 : 1 ≤ W * δ⁻¹ := by
    have := mul_le_mul hW hδinv1 zero_le_one hW0.le
    linarith
  have hWK : W ≤ W * δ⁻¹ := by
    have := mul_le_mul_of_nonneg_left hδinv1 hW0.le
    linarith
  have hδK : δ⁻¹ ≤ W * δ⁻¹ := by
    have := mul_le_mul_of_nonneg_right hW hinv0
    linarith
  have hR1 : 1 ≤ 1 + 2 * W + 8 * δ⁻¹ := by linarith
  have hRK : 1 + 2 * W + 8 * δ⁻¹ ≤ 11 * (W * δ⁻¹) := by linarith
  have hR0 : 0 ≤ 1 + 2 * W + 8 * δ⁻¹ := by linarith
  have hRp1 : 1 ≤ (1 + 2 * W + 8 * δ⁻¹) ^ p := one_le_pow₀ hR1
  have hBD : B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D ≤ (B + D) * (1 + 2 * W + 8 * δ⁻¹) ^ p := by
    have := mul_le_mul_of_nonneg_left hRp1 hD
    nlinarith
  have hBD0 : 0 ≤ B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D :=
    add_nonneg (mul_nonneg hB (pow_nonneg hR0 p)) hD
  have hpow1 : (B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D) ^ degree
      ≤ ((B + D) * (1 + 2 * W + 8 * δ⁻¹) ^ p) ^ degree :=
    pow_le_pow_left₀ hBD0 hBD degree
  have hCA : 0 ≤ C * (A * (1 + 2 * W + 8 * δ⁻¹) ^ p) :=
    mul_nonneg hC (mul_nonneg hA (pow_nonneg hR0 p))
  have hnum : C * (A * (1 + 2 * W + 8 * δ⁻¹) ^ p) * (B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D) ^ degree
      ≤ C * A * (B + D) ^ degree * (1 + 2 * W + 8 * δ⁻¹) ^ (p * (degree + 1)) := by
    calc C * (A * (1 + 2 * W + 8 * δ⁻¹) ^ p) * (B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D) ^ degree
        ≤ C * (A * (1 + 2 * W + 8 * δ⁻¹) ^ p) * ((B + D) * (1 + 2 * W + 8 * δ⁻¹) ^ p) ^ degree :=
          mul_le_mul_of_nonneg_left hpow1 hCA
      _ = C * A * (B + D) ^ degree * (1 + 2 * W + 8 * δ⁻¹) ^ (p * (degree + 1)) := by
          rw [mul_pow, ← pow_mul, show p * (degree + 1) = p * degree + p by ring, pow_add]
          ring
  have hRpow : (1 + 2 * W + 8 * δ⁻¹) ^ (p * (degree + 1))
      ≤ (11 * (W * δ⁻¹)) ^ (p * (degree + 1)) :=
    pow_le_pow_left₀ hR0 hRK _
  have hCAB : 0 ≤ C * A * (B + D) ^ degree :=
    mul_nonneg (mul_nonneg hC hA) (pow_nonneg (add_nonneg hB hD) _)
  have hnum2 : C * (A * (1 + 2 * W + 8 * δ⁻¹) ^ p) * (B * (1 + 2 * W + 8 * δ⁻¹) ^ p + D) ^ degree
      ≤ C * A * (B + D) ^ degree * (11 ^ (p * (degree + 1)) * (W * δ⁻¹) ^ (p * (degree + 1))) := by
    calc _ ≤ C * A * (B + D) ^ degree * (1 + 2 * W + 8 * δ⁻¹) ^ (p * (degree + 1)) := hnum
      _ ≤ C * A * (B + D) ^ degree * (11 * (W * δ⁻¹)) ^ (p * (degree + 1)) :=
          mul_le_mul_of_nonneg_left hRpow hCAB
      _ = C * A * (B + D) ^ degree * (11 ^ (p * (degree + 1)) * (W * δ⁻¹) ^ (p * (degree + 1))) := by
          rw [mul_pow (11 : ℝ) (W * δ⁻¹) (p * (degree + 1))]
  have e0 : W * δ⁻¹ * (c * δ / W) = c := by
    calc W * δ⁻¹ * (c * δ / W) = c * (W * W⁻¹) * (δ⁻¹ * δ) := by ring
      _ = c := by rw [mul_inv_cancel₀ hW0', inv_mul_cancel₀ hδ0, mul_one, mul_one]
  have e1 : (W * δ⁻¹) ^ q * (c * δ / W) ^ q = c ^ q := by
    rw [← mul_pow, e0]
  have e2 : c⁻¹ ^ q * c ^ q = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
  have e3 : W ^ (p * (degree + 1) + q) * δ⁻¹ ^ (p * (degree + 1) + q)
      = (W * δ⁻¹) ^ (p * (degree + 1)) * (W * δ⁻¹) ^ q := by
    rw [← mul_pow, ← pow_add]
  have hY : 0 < (c * δ / W) ^ q := pow_pos (div_pos (mul_pos hc hδ) hW0) q
  rw [div_le_iff₀ hY]
  have key : C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q
      * W ^ (p * (degree + 1) + q) * δ⁻¹ ^ (p * (degree + 1) + q) * (c * δ / W) ^ q
      = C * A * (B + D) ^ degree * (11 ^ (p * (degree + 1)) * (W * δ⁻¹) ^ (p * (degree + 1))) := by
    calc C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q
          * W ^ (p * (degree + 1) + q) * δ⁻¹ ^ (p * (degree + 1) + q) * (c * δ / W) ^ q
        = (C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q)
          * (W ^ (p * (degree + 1) + q) * δ⁻¹ ^ (p * (degree + 1) + q)) * (c * δ / W) ^ q := by
          ring
      _ = (C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q)
          * ((W * δ⁻¹) ^ (p * (degree + 1)) * (W * δ⁻¹) ^ q) * (c * δ / W) ^ q := by
          rw [e3]
      _ = (C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q)
          * (W * δ⁻¹) ^ (p * (degree + 1)) * ((W * δ⁻¹) ^ q * (c * δ / W) ^ q) := by
          ring
      _ = (C * A * (B + D) ^ degree * 11 ^ (p * (degree + 1)) * c⁻¹ ^ q)
          * (W * δ⁻¹) ^ (p * (degree + 1)) * c ^ q := by
          rw [e1]
      _ = C * A * (B + D) ^ degree * (11 ^ (p * (degree + 1)) * (W * δ⁻¹) ^ (p * (degree + 1)))
          * (c⁻¹ ^ q * c ^ q) := by
          ring
      _ = C * A * (B + D) ^ degree * (11 ^ (p * (degree + 1)) * (W * δ⁻¹) ^ (p * (degree + 1))) := by
          rw [e2, mul_one]
  exact hnum2.trans (le_of_eq key.symm)

end Hilbert16.MixedLayers
