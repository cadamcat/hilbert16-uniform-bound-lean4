import Hilbert16.Blueprint.PacketBounds
/-!
# Paying the actual directional cutoff defect at a selected join

The two logarithmic derivative bounds control the cutoff's complex
first-order defect. An adjacent-value error absorbs that loss while
retaining half of the original positive join precision.
Source: 03-separation.tex:270–294,379–411,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

/-- The logarithmic positive norm controls the actual norm. -/
theorem probe_norm_le_exp_logPlusNorm (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  unfold logPlusNorm
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right _ _

/-- The two actual coordinate derivative bounds control the complex defect. -/
theorem probe_directional_defect_bound {a b : ℂ} {t : ℝ}
    (ha : logPlusNorm a ≤ t) (hb : logPlusNorm b ≤ t) :
    ‖a - Complex.I * b‖ ≤ 2 * Real.exp t := by
  calc
    _ ≤ ‖a‖ + ‖Complex.I * b‖ := norm_sub_le _ _
    _ = ‖a‖ + ‖b‖ := by simp [norm_mul]
    _ ≤ Real.exp t + Real.exp t :=
      add_le_add ((probe_norm_le_exp_logPlusNorm a).trans (Real.exp_le_exp.mpr ha))
        ((probe_norm_le_exp_logPlusNorm b).trans (Real.exp_le_exp.mpr hb))
    _ = _ := by ring

/-- A paid cutoff derivative loss preserves half of the actual join precision. -/
theorem probe_join_defect_decay {gap a b : ℂ} {t cost K β : ℝ}
    (hK : 0 ≤ K) (hpaid : t ≤ (β / 2) * cost)
    (ha : logPlusNorm a ≤ t) (hb : logPlusNorm b ≤ t)
    (hgap : ‖gap‖ ≤ K * Real.exp (-β * cost)) :
    ‖gap * (a - Complex.I * b)‖ ≤ (2 * K) * Real.exp (-(β / 2) * cost) := by
  have hdefect := probe_directional_defect_bound ha hb
  have hexp : Real.exp (-β * cost) * Real.exp t ≤ Real.exp (-(β / 2) * cost) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ = ‖gap‖ * ‖a - Complex.I * b‖ := norm_mul _ _
    _ ≤ (K * Real.exp (-β * cost)) * (2 * Real.exp t) :=
      mul_le_mul hgap hdefect (norm_nonneg _) (mul_nonneg hK (Real.exp_nonneg _))
    _ = (2 * K) * (Real.exp (-β * cost) * Real.exp t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
