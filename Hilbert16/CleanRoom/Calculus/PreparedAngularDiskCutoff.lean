import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
/-! # The common numerical cutoff for angular logarithmic disks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- A common numerical scale floor fits width four in the prepared
half-disks, including the factor two from the real lower speed bound.
Source: `02-flags.tex:369–385,508–552`. -/
theorem preparedAngularDisk_cutoff (power : ℕ) :
    ∃ floor : ℝ, 1 ≤ floor ∧ ∀ f : ℝ, floor ≤ f →
      32 * (1 + Real.log f) ^ power ≤ f := by
  obtain ⟨clock, pay⟩ := polylog_over_scale_le_of_clock power
  let start := max clock (2 * Real.log 32)
  have logNonnegative := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)
  have nonnegative : 0 ≤ start :=
    (show 0 ≤ 2 * Real.log 32 by linarith only [logNonnegative]).trans (le_max_right clock (2 * Real.log 32))
  refine ⟨Real.exp start, Real.one_le_exp nonnegative, ?_⟩
  intro f hf
  have small : Real.exp (-start / 2) ≤ (32 : ℝ)⁻¹ := by
    have compare : -start / 2 ≤ -Real.log 32 := by
      have := le_max_right clock (2 * Real.log 32)
      dsimp only [start]
      linarith only [this]
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 32)] using Real.exp_le_exp.mpr compare
  have estimate := pay start f (le_max_left _ _) hf
  have fPositive := (Real.exp_pos start).trans_le hf
  have multiplied := mul_le_mul_of_nonneg_right small fPositive.le
  linarith only [estimate.trans multiplied]

#print axioms preparedAngularDisk_cutoff

end Hilbert16.CleanRoom
