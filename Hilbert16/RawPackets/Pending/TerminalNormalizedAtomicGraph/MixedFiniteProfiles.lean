import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedField
/-! # Division-free mixed profiles at finite clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

def mixedFiniteProfiles (R : MixedRateList) (L W t : ℝ) (e : Space R.count) : Space R.count :=
  fun j => e j * Real.exp (-((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) * t)

/-- The actual mixed profile identity is taken on the original nonzero
length domain before passing to a finite corner.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945. -/
theorem mixedProfiles_eq_finite (R : MixedRateList) (L W t : ℝ) (e : Space R.count)
    (hL : L ≠ 0) : mixedProfiles R L W t e = mixedFiniteProfiles R L W t e := by
  ext j
  have hrate : R.rate (W / L) j * L = (R.intercept j : ℝ) * L + (R.slope j : ℝ) * W := by
    rw [mul_comm]
    exact (mixed_linear_rate_eq R L W hL j).symm
  change e j * Real.exp (-R.rate (W / L) j * L * t) = _
  rw [show -R.rate (W / L) j * L * t = -(R.rate (W / L) j * L) * t by ring, hrate]
  rfl

theorem mixedFiniteProfiles_coord_analytic (R : MixedRateList)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L W t e : X → ℝ} {x : X} (j : Fin R.count)
    (hL : AnalyticAt ℝ L x) (hW : AnalyticAt ℝ W x)
    (ht : AnalyticAt ℝ t x) (he : AnalyticAt ℝ e x) :
    AnalyticAt ℝ (fun x => e x * Real.exp
      (-((R.intercept j : ℝ) * L x + (R.slope j : ℝ) * W x) * t x)) x :=
  he.mul (AnalyticAt.rexp' (((analyticAt_const.mul hL).add (analyticAt_const.mul hW)).neg.mul ht))

/-- Nonnegative affine rates keep the entire closed time interval inside
the original amplitude box, including zero rate faces.
Source: 10-terminal.tex:973–1029. -/
theorem mixedFiniteProfiles_norm_le (R : MixedRateList) (L W t : ℝ) (e : Space R.count)
    (rates : ∀ j, 0 ≤ (R.intercept j : ℝ) * L + (R.slope j : ℝ) * W)
    (ht : 0 ≤ t) : ‖mixedFiniteProfiles R L W t e‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have hexp : Real.exp (-((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rates j)) ht)
  calc
    ‖mixedFiniteProfiles R L W t e j‖ = ‖e j‖ *
        Real.exp (-((R.intercept j : ℝ) * L + (R.slope j : ℝ) * W) * t) := by
      simp only [mixedFiniteProfiles, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = ‖e j‖ := mul_one _
    _ ≤ ‖e‖ := norm_le_pi_norm _ _

end Hilbert16.RawPackets
