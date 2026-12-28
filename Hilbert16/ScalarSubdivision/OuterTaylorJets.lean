import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.OuterTaylorBounds
import Hilbert16.ScalarSubdivision.OuterTaylorFields
/-! # Logarithmic derivative bounds on outer monomial regions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem outer_cauchy_room {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Metric.closedBall z (‖z‖ / 4)) :
    w ≠ 0 ∧ ‖z‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  have hnz := norm_pos_iff.mpr hz
  have hdist : ‖w - z‖ ≤ ‖z‖ / 4 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hupper : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - z) z
  have hlower : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
    simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (z - w) w
  refine ⟨norm_pos_iff.mp (by linarith), by linarith, by linarith⟩

/-- A Cauchy circle proportional to the state controls the actual
logarithmic derivative without differentiating the coefficient data.
Source: 09-subdivision.tex:472–477,243–254. -/
theorem outerTaylorCorrection_jet_bounds {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {H : ℂ → ℂ} {R M ρ : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R))
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖H w‖ ≤ M)
    (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1) {z : ℂ} (hz : z ≠ 0) (hroom : ‖z‖ < R / 4)
    (hscale : coefficientScaleRadius leading lower ≤ ρ * ‖z‖ / 2) :
    ‖outerTaylorCorrection leading lower H z‖ +
      ‖z * deriv (outerTaylorCorrection leading lower H) z‖ ≤
        5 * ((m : ℝ) * ρ + 2 * ‖z‖ * M) := by
  let U : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < R}
  have hsub : Metric.closedBall z (‖z‖ / 4) ⊆ U := by
    intro w hw
    obtain ⟨hwne, _, hwu⟩ := outer_cauchy_room hz hw
    exact ⟨hwne, by linarith⟩
  have hE : AnalyticOnNhd ℂ (outerTaylorCorrection leading lower H) U := by
    intro w hw
    exact outerTaylorCorrection_analyticAt leading lower
      (hH w (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hw.2))) hw.1
  have hb (w : ℂ) (hw : w ∈ Metric.closedBall z (‖z‖ / 4)) :
      ‖outerTaylorCorrection leading lower H w‖ ≤ (m : ℝ) * ρ + 2 * ‖z‖ * M := by
    obtain ⟨hwne, hwl, hwu⟩ := outer_cauchy_room hz hw
    have hscale' : coefficientScaleRadius leading lower ≤ ρ * ‖w‖ := by
      apply hscale.trans
      calc
        _ = ρ * (‖z‖ / 2) := by ring
        _ ≤ ρ * ‖w‖ := mul_le_mul_of_nonneg_left hwl hρ
    have hbw : ‖H w‖ ≤ M := hbound w (Metric.mem_closedBall.mpr (by
      simpa only [dist_zero_right] using (show ‖w‖ ≤ R / 2 by linarith)))
    exact (outerTaylorCorrection_bound leading lower H hwne hρ hρone hscale' hbw).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hwu hM))
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
    (show 0 < ‖z‖ / 4 by positivity)
    (hE.differentiableOn.diffContOnCl_ball hsub)
    (fun w hw => hb w (Metric.sphere_subset_closedBall hw))
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hd
  have hlog : ‖z * deriv (outerTaylorCorrection leading lower H) z‖ ≤
      4 * ((m : ℝ) * ρ + 2 * ‖z‖ * M) := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hd hnz.le).trans_eq
    field_simp
  have hzmem : z ∈ Metric.closedBall z (‖z‖ / 4) := Metric.mem_closedBall_self (by positivity)
  linarith [hb z hzmem]

#print axioms outer_cauchy_room
#print axioms outerTaylorCorrection_jet_bounds

end Hilbert16.ScalarSubdivision
