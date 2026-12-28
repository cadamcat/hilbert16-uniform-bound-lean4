import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Mixed profiles are bounded by their amplitudes
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `pi_norm_le_iff_of_nonneg`; each coordinate is `|e j| * exp (-ρ_j L t)` with
`ρ_j L t ≥ 0`, so `exp ≤ 1` (`Real.exp_le_one_iff`); `Complex.norm_real`, `norm_le_pi_norm`. -/
/-- With positive rates and nonnegative times the complexified profiles are bounded by the
amplitude. -/
theorem norm_complexify_mixedProfiles_le (R : MixedRateList) {L W t : ℝ} (hL : 0 < L)
    (hr : ∀ j, 0 < R.rate (W / L) j) (ht : 0 ≤ t) (e : Space R.count) :
    ‖complexify (mixedProfiles R L W t e)‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have hprofile : 0 ≤ R.rate (W / L) j * L * t :=
    mul_nonneg (mul_nonneg (hr j).le hL.le) ht
  have hexp : Real.exp (-R.rate (W / L) j * L * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hneg : -R.rate (W / L) j * L * t = -(R.rate (W / L) j * L * t) := by ring
    rw [hneg]
    exact neg_nonpos.mpr hprofile
  calc
    ‖complexify (mixedProfiles R L W t e) j‖ =
        ‖e j‖ * Real.exp (-R.rate (W / L) j * L * t) := by
          simp only [complexify, mixedProfiles, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ ≤ ‖e‖ := by rw [mul_one]; exact norm_le_pi_norm e j

end Hilbert16.MixedLayers
