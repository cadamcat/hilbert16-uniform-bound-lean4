import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchInnerBounds
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DominantLinearDrift
/-! # Actual inner-field bounds in the large-slope regime -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- The true inner field has a first-jet lower bound and a larger-disk
upper bound relative to the exact logarithmic drift. The derivative
estimate follows from the actual drift-free field by Cauchy's estimate.
Source: 09-subdivision.tex:511–515. -/
theorem large_slope_inner_bounds (C : RegularCriticalBranch P B n θ)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ β U : ℝ, 0 < δ ∧ 0 < β ∧ 0 < U ∧
      ∀ q ∈ C.center.base, ∀ s : ℝ, 0 < s → s ≤ δ → C.radius q ≤ K * s →
        ∀ h γ : ℝ, h ≠ 0 → β ≤ |γ / C.innerLeading q h s| →
          γ ≠ 0 ∧
          (∀ z ∈ Metric.ball (0 : ℂ) (2 * H), ‖C.innerExtension q h s γ z‖ ≤ |γ| * U) ∧
          ∀ z : ℂ, ‖z‖ ≤ H → |γ| / 2 ≤ ‖deriv (C.innerExtension q h s γ) z‖ := by
  let δ := min 1 (B.radius / (4 * H))
  let M := C.innerUpperConstant K H 1 0
  let J := M / (H / 4)
  let β := 2 * (J + 1)
  let U := M / β + 2 * H
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos B.radius_positive (by positivity))
  have hM : 0 < M := C.innerUpperConstant_positive (by linarith) hH zero_le_one le_rfl
  have hJ : 0 < J := div_pos hM (by positivity)
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hU : 0 < U := add_pos (div_pos hM hβ) (by positivity)
  refine ⟨δ, β, U, hδ, hβ, hU, ?_⟩
  intro q hq s hs hsδ hscale h γ hh hslope
  have hsone : s ≤ 1 := hsδ.trans (min_le_left _ _)
  have hroom : s * (2 * H) ≤ B.radius / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp (hsδ.trans (min_le_right _ _))
    nlinarith
  have hL := C.innerLeading_ne_zero hq hh (ne_of_gt hs)
  have hγ : β * |C.innerLeading q h s| ≤ |γ| := by
    rw [abs_div] at hslope
    exact (le_div_iff₀ (abs_pos.mpr hL)).mp hslope
  have hγpos : 0 < |γ| := (mul_pos hβ (abs_pos.mpr hL)).trans_le hγ
  have hF := C.innerExtension_analytic hq hs hH hroom h 0
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) (2 * H),
      ‖C.innerExtension q h s 0 z‖ ≤ |C.innerLeading q h s| * M := by
    intro z hz
    exact C.innerExtension_norm_le hq hK hH (show 0 ≤ (0 : ℝ) by rfl)
      hs hsone hroom hscale hh (by simp) hz
  have hfun : C.innerExtension q h s γ = fun z : ℂ =>
      C.innerExtension q h s 0 z - (γ : ℂ) * z := by
    funext z
    simp only [innerExtension, Complex.ofReal_zero, zero_mul, sub_zero]
  refine ⟨abs_pos.mp hγpos, ?_, ?_⟩
  · intro z hz
    rw [hfun]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      dominant_linear_drift_upper (γ := (γ : ℂ)) hM.le hβ
        (hbound z hz) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hγ)
        (show ‖z‖ ≤ 2 * H by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le)
  · intro z hz
    rw [hfun]
    have hdom : |C.innerLeading q h s| * M / (H / 4) ≤ |γ| / 2 := by
      have hβJ : 2 * J ≤ β := by dsimp only [β]; linarith
      have hmul := mul_le_mul_of_nonneg_right hβJ (abs_nonneg (C.innerLeading q h s))
      have heq : |C.innerLeading q h s| * M / (H / 4) = |C.innerLeading q h s| * J := by
        dsimp only [J]
        ring
      rw [heq]
      nlinarith
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      dominant_linear_drift_derivative (γ := (γ : ℂ)) hH hF hbound
        (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hdom) hz

end RegularCriticalBranch

#print axioms RegularCriticalBranch.large_slope_inner_bounds

end Hilbert16.ScalarSubdivision
