import Hilbert16.TerminalAnnuli.L2EndSum
/-!
# From end-sums to an `O(ε)` displacement bound

The half-margin displacement is at most `C₀(S₁+S₂)C₁` with end-sums
`S₁, S₂ ≤ rε`; hence at most `C₀(2rε)C₁` for nonnegative outer factors.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

/-- End-sums combined into an `O(ε)` displacement bound. -/
theorem displacement_Oε_arith (z C₀ S₁ S₂ C₁ r ε : ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h1 : S₁ ≤ r * ε) (h2 : S₂ ≤ r * ε)
    (H : |z| ≤ C₀ * (S₁ + S₂) * C₁) :
    |z| ≤ C₀ * (2 * r * ε) * C₁ := by
  have hSS : S₁ + S₂ ≤ 2 * r * ε := by linarith
  have hC0S : C₀ * (S₁ + S₂) ≤ C₀ * (2 * r * ε) :=
    mul_le_mul_of_nonneg_left hSS hC₀
  have hfin : C₀ * (S₁ + S₂) * C₁ ≤ C₀ * (2 * r * ε) * C₁ :=
    mul_le_mul_of_nonneg_right hC0S hC₁
  linarith

#print axioms displacement_Oε_arith

end Hilbert16.TerminalAnnuli
