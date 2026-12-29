import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.CoupledGrowth.Top
/-!
# Real part of the inward fractional power

Source: 03-separation.tex:556–573,640–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- `|arcsin y| ≤ (π/2)|y|` on `[-1, 1]`. -/
theorem abs_arcsin_le {y : ℝ} (hy : |y| ≤ 1) : |Real.arcsin y| ≤ Real.pi / 2 * |y| := by
  have hπ := Real.pi_pos
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.arcsin t ≤ Real.pi / 2 * t := by
    intro t ht0 ht1
    have ha0 := Real.arcsin_nonneg.mpr ht0
    have ha1 := Real.arcsin_le_pi_div_two t
    have hsin := Real.sin_arcsin (by linarith) ht1
    have h := Real.mul_le_sin ha0 ha1
    rw [hsin] at h
    have : Real.arcsin t = Real.pi / 2 * (2 / Real.pi * Real.arcsin t) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.arcsin_nonneg.mpr hy0)]
    exact key y hy0 (by rw [abs_of_nonneg hy0] at hy; exact hy)
  · rw [abs_of_neg hy0, abs_of_nonpos (Real.arcsin_nonpos.mpr hy0.le), ← Real.arcsin_neg]
    exact key (-y) (by linarith) (by rw [abs_of_neg hy0] at hy; exact hy)

/-- Inside the phase strip, rotating by a bounded multiple of the argument
does not decrease the cosine. -/
theorem cos_le_cos_sub_mul_arg {w : ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hw : K * Real.pi / 4 ≤ ‖w‖) (hre : 0 ≤ w.re) (him : |w.im| ≤ Real.pi) :
    Real.cos w.im ≤ Real.cos (w.im - K * Complex.arg w) := by
  have hπ := Real.pi_pos
  by_cases hw0 : w = 0
  · simp [hw0]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [Complex.arg_of_re_nonneg hre]
  set θ := w.im with hθ
  set y := θ / ‖w‖ with hy
  have hy1 : |y| ≤ 1 := by
    rw [hy, abs_div, abs_norm, div_le_one hn]; exact Complex.abs_im_le_norm w
  have harc := abs_arcsin_le hy1
  have hKα : |K * Real.arcsin y| ≤ 2 * |θ| := by
    rw [abs_mul, abs_of_nonneg hK0]
    have h1 := mul_le_mul_of_nonneg_left harc hK0
    have h2 : K * (Real.pi / 2 * |y|) = K * Real.pi / 2 / ‖w‖ * |θ| := by
      rw [hy, abs_div, abs_norm]; field_simp
    have h3 : K * Real.pi / 2 / ‖w‖ ≤ 2 := by
      rw [div_le_iff₀ hn]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg θ)
    linarith
  have hsame : |θ - K * Real.arcsin y| ≤ |θ| := by
    rcases le_or_gt 0 θ with hθ0 | hθ0
    · have hy0 : 0 ≤ y := div_nonneg hθ0 hn.le
      have hα0 : 0 ≤ K * Real.arcsin y := mul_nonneg hK0 (Real.arcsin_nonneg.mpr hy0)
      rw [abs_of_nonneg hα0, abs_of_nonneg hθ0] at hKα
      rw [abs_of_nonneg hθ0, abs_le]
      constructor <;> linarith
    · have hy0 : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hθ0.le hn.le
      have hα0 : K * Real.arcsin y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK0 (Real.arcsin_nonpos.mpr hy0)
      rw [abs_of_nonpos hα0, abs_of_neg hθ0] at hKα
      rw [abs_of_neg hθ0, abs_le]
      constructor <;> linarith
  rw [← Real.cos_abs θ, ← Real.cos_abs (θ - K * Real.arcsin y)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) him hsame

/-- The inward fractional-power term has real part at least the scaled real
part of the scale itself. -/
theorem re_exp_div_exp_mul_log_ge {w : ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hw : K * Real.pi / 4 ≤ ‖w‖) (hre : 0 ≤ w.re) (him : |w.im| ≤ Real.pi) :
    Real.exp (-(K * Real.log ‖w‖)) * (Complex.exp w).re ≤
      (Complex.exp w / Complex.exp ((K : ℂ) * Complex.log w)).re := by
  rw [← Complex.exp_sub, Complex.exp_re, Complex.exp_re, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.log_re, Complex.log_im]
  have hcos := cos_le_cos_sub_mul_arg hK0 hw hre him
  have hpos : 0 < Real.exp w.re * Real.exp (-(K * Real.log ‖w‖)) := by positivity
  calc Real.exp (-(K * Real.log ‖w‖)) * (Real.exp w.re * Real.cos w.im) =
      Real.exp w.re * Real.exp (-(K * Real.log ‖w‖)) * Real.cos w.im := by ring
    _ ≤ Real.exp w.re * Real.exp (-(K * Real.log ‖w‖)) *
        Real.cos (w.im - K * Complex.arg w) := mul_le_mul_of_nonneg_left hcos hpos.le
    _ = Real.exp (w.re - K * Real.log ‖w‖) * Real.cos (w.im - K * Complex.arg w) := by
        rw [show w.re - K * Real.log ‖w‖ = w.re + -(K * Real.log ‖w‖) by ring, Real.exp_add]

end Hilbert16.PackageProofs.SourceRatios
