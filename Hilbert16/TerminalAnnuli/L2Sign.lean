import Hilbert16.TerminalAnnuli.L2Admit
/-!
# Sign preservation near a signed center

If `κ = ±1` signs the center (`κ |A₀ᶜ| = A₀ᶜ ≠ 0`) and `A₀` is closer than
`|A₀ᶜ|`, then `κ` signs `A₀` as well.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

/-- Sign preservation near a signed nonzero center. -/
theorem sign_preserved (kap : ℝ) (hkap : kap = 1 ∨ kap = -1)
    (A0c A0 : ℝ) (hA0c : A0c ≠ 0) (hκc : kap * |A0c| = A0c)
    (hnear : |A0 - A0c| < |A0c|) :
    kap * A0 = |A0| ∧ kap * |A0| = A0 ∧ A0 ≠ 0 := by
  rcases hkap with rfl | rfl
  · -- kap = 1: center positive
    have hpos : 0 < A0c := by
      have h : |A0c| = A0c := by
        have h0 := hκc
        rwa [one_mul] at h0
      rw [← h]
      exact abs_pos.mpr hA0c
    have hA0pos : 0 < A0 := by
      have hmem := abs_lt.mp hnear
      have habs : |A0c| = A0c := abs_of_pos hpos
      linarith
    refine ⟨?_, ?_, ne_of_gt hA0pos⟩
    · rw [one_mul, abs_of_pos hA0pos]
    · rw [one_mul, abs_of_pos hA0pos]
  · -- kap = -1: center negative
    have hneg : A0c < 0 := by
      have h : (-1 : ℝ) * |A0c| = A0c := hκc
      have habs : (0 : ℝ) < |A0c| := abs_pos.mpr hA0c
      linarith
    have hA0neg : A0 < 0 := by
      have hmem := abs_lt.mp hnear
      have habs : |A0c| = -A0c := abs_of_neg hneg
      linarith
    refine ⟨?_, ?_, ne_of_lt hA0neg⟩
    · rw [abs_of_neg hA0neg]; ring
    · rw [abs_of_neg hA0neg]; ring

#print axioms sign_preserved

end Hilbert16.TerminalAnnuli
