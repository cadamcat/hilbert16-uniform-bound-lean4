import Hilbert16.Blueprint.PacketBounds
/-!
# Exponential decay of a seam's derivative defect

An exponentially small adjacent-value difference absorbs the logarithmic
derivative loss of the seam, retaining half of its original precision.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Hilbert16.Blueprint

theorem norm_le_exp_logPlusNorm (z : ℂ) :
    ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  unfold logPlusNorm
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right _ _

theorem directional_defect_norm_le {a b : ℂ} {t : ℝ}
    (ha : logPlusNorm a ≤ t) (hb : logPlusNorm b ≤ t) :
    ‖a - Complex.I * b‖ ≤ 2 * Real.exp t := by
  calc
    _ ≤ ‖a‖ + ‖Complex.I * b‖ := norm_sub_le _ _
    _ = ‖a‖ + ‖b‖ := by simp [norm_mul]
    _ ≤ Real.exp t + Real.exp t :=
      add_le_add ((norm_le_exp_logPlusNorm a).trans (Real.exp_le_exp.mpr ha))
        ((norm_le_exp_logPlusNorm b).trans (Real.exp_le_exp.mpr hb))
    _ = 2 * Real.exp t := by ring

theorem seam_defect_decay {gap a b : ℂ} {loss cost K β : ℝ}
    (hK : 0 ≤ K) (hcost : 0 ≤ cost) (hloss : loss ≤ β / 2)
    (ha : logPlusNorm a ≤ loss * cost) (hb : logPlusNorm b ≤ loss * cost)
    (hgap : ‖gap‖ ≤ K * Real.exp (-β * cost)) :
    ‖gap * (a - Complex.I * b)‖ ≤ (2 * K) * Real.exp (-(β / 2) * cost) := by
  have hdefect := directional_defect_norm_le ha hb
  have hexp : Real.exp (-β * cost) * Real.exp (loss * cost) ≤
      Real.exp (-(β / 2) * cost) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hloss hcost
    nlinarith
  calc
    _ = ‖gap‖ * ‖a - Complex.I * b‖ := norm_mul _ _
    _ ≤ (K * Real.exp (-β * cost)) * (2 * Real.exp (loss * cost)) :=
      mul_le_mul hgap hdefect (norm_nonneg _) (mul_nonneg hK (Real.exp_nonneg _))
    _ = (2 * K) * (Real.exp (-β * cost) * Real.exp (loss * cost)) := by ring
    _ ≤ (2 * K) * Real.exp (-(β / 2) * cost) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
