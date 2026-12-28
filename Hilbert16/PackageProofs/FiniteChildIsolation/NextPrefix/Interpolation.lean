import Hilbert16.Blueprint.CoupledPackets
/-!
# Finite interpolation and its selected local values

A preceding cutoff equal to one and a zero tail select a pure value.
With one varying cutoff the recursion is the two-piece interpolation.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Successively interpolate the next value with its selected cutoff. -/
def successiveInterpolation (f χ : ℕ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | q + 1 => (1 - χ q) * successiveInterpolation f χ q + χ q * f (q + 1)

private theorem successiveInterpolation_zero_tail (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j ≤ q) (hzero : ∀ a, j ≤ a → a < q → χ a = 0) :
    successiveInterpolation f χ q = successiveInterpolation f χ j := by
  induction q with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ q ih =>
    by_cases hj : j = q + 1
    · subst j; rfl
    · have hle : j ≤ q := by omega
      rw [successiveInterpolation, hzero q hle (Nat.lt_succ_self q)]
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        ih hle (fun a hja haq => hzero a hja (haq.trans (Nat.lt_succ_self q)))

/-- A preceding cutoff equal to one and a zero tail select exactly the
prescribed pure value. -/
theorem successiveInterpolation_on_piece (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j ≤ q) (hprevious : 0 < j → χ (j - 1) = 1)
    (hzero : ∀ a, j ≤ a → a < q → χ a = 0) :
    successiveInterpolation f χ q = f j := by
  rw [successiveInterpolation_zero_tail f χ hjq hzero]
  cases j with
  | zero => rfl
  | succ j =>
    have hχ : χ j = 1 := by simpa only [Nat.add_sub_cancel] using hprevious (by omega)
    simp only [successiveInterpolation, hχ, sub_self, zero_mul, one_mul, zero_add]

/-- When only one cutoff varies, the finite recursion is its actual
two-piece interpolation. -/
theorem successiveInterpolation_on_join (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j < q) (hprevious : 0 < j → χ (j - 1) = 1)
    (hzero : ∀ a, j < a → a < q → χ a = 0) :
    successiveInterpolation f χ q = (1 - χ j) * f j + χ j * f (j + 1) := by
  rw [successiveInterpolation_zero_tail f χ (Nat.succ_le_of_lt hjq)
    (fun a hja haq => hzero a (by omega) haq), successiveInterpolation]
  rw [successiveInterpolation_on_piece f χ le_rfl hprevious (by omega)]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
