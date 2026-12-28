import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Velocities of the layer polygon
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `‖Complex.log q‖ ≤ |Real.log ‖q‖| + |Complex.arg q| ≤ Real.log ‖q‖ + Real.pi` (`Complex.log_re`, `Complex.log_im`, `Complex.abs_arg_le_pi`, `norm_le_abs_re_add_abs_im`), and `Real.log ‖q‖ ≤ ‖q‖` (`Real.log_le_sub_one_of_pos`, `‖q‖ > 0`). `fin_cases j`; `simp [polygonVelocity, polygonOffset]`; segment 1: `‖q - 2 log q‖ ≤ ‖q‖ + 2 ‖log q‖`. -/
private theorem norm_log_le_norm_add_pi {T : ℝ} {q : ℂ}
    (hT : 5 ≤ T) (hq : q ∈ clockSector T 3) :
    ‖Complex.log q‖ ≤ ‖q‖ + Real.pi := by
  have hqre : 5 < q.re := by linarith [hq.1]
  have hnormLower : 5 < ‖q‖ := by
    have h := Complex.abs_re_le_norm q
    rw [abs_of_nonneg (by linarith : 0 ≤ q.re)] at h
    linarith
  have hrpos : 0 < ‖q‖ := by linarith
  have hlognonneg : 0 ≤ Real.log ‖q‖ :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖q‖)
  have hlogle : Real.log ‖q‖ ≤ ‖q‖ := by
    have h := Real.log_le_sub_one_of_pos hrpos
    linarith
  calc
    ‖Complex.log q‖ ≤ |(Complex.log q).re| + |(Complex.log q).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖q‖| + |Complex.arg q| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ ‖q‖ + Real.pi := by
      rw [abs_of_nonneg hlognonneg]
      have harg := Complex.abs_arg_le_pi q
      linarith

/-- On the logarithmic sector every polygon velocity is bounded by three times the clock modulus plus a constant. -/
theorem polygonVelocity_norm_le {T : ℝ} (hT : 5 ≤ T) {q : ℂ} (hq : q ∈ clockSector T 3)
    (j : Fin 3) : ‖polygonVelocity q j‖ ≤ 3 * ‖q‖ + 2 * Real.pi := by
  have hlog := norm_log_le_norm_add_pi hT hq
  fin_cases j <;> simp [polygonVelocity, polygonOffset] at *
  · calc
      ‖Complex.log q‖ ≤ ‖q‖ + Real.pi := hlog
      _ ≤ 3 * ‖q‖ + 2 * Real.pi := by
        nlinarith [norm_nonneg q, Real.pi_pos]
  · calc
      ‖q - 2 * Complex.log q‖ ≤ ‖q‖ + ‖2 * Complex.log q‖ := norm_sub_le _ _
      _ = ‖q‖ + 2 * ‖Complex.log q‖ := by simp
      _ ≤ ‖q‖ + 2 * (‖q‖ + Real.pi) := by nlinarith [norm_nonneg (Complex.log q)]
      _ = 3 * ‖q‖ + 2 * Real.pi := by ring
  · calc
      ‖Complex.log q‖ ≤ ‖q‖ + Real.pi := hlog
      _ ≤ 3 * ‖q‖ + 2 * Real.pi := by
        nlinarith [norm_nonneg q, Real.pi_pos]

end Hilbert16.OneRateLayers
