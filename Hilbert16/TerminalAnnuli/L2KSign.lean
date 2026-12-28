import Hilbert16.TerminalAnnuli.L2Sign
/-!
# The slope sign at a signed nonzero center is `±1`

From `κ |A₀ᶜ| = A₀ᶜ ≠ 0`, cancel the nonzero `|A₀ᶜ|` to get `κ = ±1`
according to the sign of the center. This discharges the sign hypothesis
of the passage-admission bridge.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

/-- The signing constant is `±1`. -/
theorem ksign_eq (kap : ℚ) (A0c : ℝ) (hA0c : A0c ≠ 0)
    (hkap : (kap : ℝ) * |A0c| = A0c) :
    (kap : ℝ) = 1 ∨ (kap : ℝ) = -1 := by
  rcases lt_or_gt_of_ne hA0c with hneg | hpos
  · right
    have habs : |A0c| = -A0c := abs_of_neg hneg
    have hne : |A0c| ≠ 0 := abs_pos.mpr hA0c |>.ne'
    have h : (kap : ℝ) * |A0c| = -1 * |A0c| := by rw [habs] at hkap ⊢; linarith
    exact mul_right_cancel₀ hne h
  · left
    have habs : |A0c| = A0c := abs_of_pos hpos
    have hne : |A0c| ≠ 0 := abs_pos.mpr hA0c |>.ne'
    have h : (kap : ℝ) * |A0c| = 1 * |A0c| := by rw [habs] at hkap ⊢; linarith
    exact mul_right_cancel₀ hne h

#print axioms ksign_eq

end Hilbert16.TerminalAnnuli
