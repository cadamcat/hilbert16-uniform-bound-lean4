import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RelativeStripDerivative.RealReference
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- First real-jet and vertical comparison bounds control the complex
first derivative inside a fixed fraction of each member's own strip.
Source: 04-calculus.tex:46–77,780–784. -/
theorem scalar_deriv_le_of_relative_strip {ι : Type} {N : ι → ℕ}
    (scalar : ∀ a, OrdinaryTest 1 (0 : Space 1) (N a)) (start : ι → ℝ)
    (C₀ C₁ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (strip : ∀ a (z : ℂ), start a < z.re →
      |z.im| < (scalar a).halfWidth → z ∈ (scalar a).domain)
    (real_jet_bound : ∀ a (u : ℝ), (u : ℂ) ∈ (scalar a).domain → start a < u →
      ‖realJet 1 (fun v => ((scalar a).real_reference v 0 : ℂ)) u‖ ≤ C₁)
    (comparison : ∀ a (u v : ℝ), (u : ℂ) + Complex.I * v ∈ (scalar a).domain → start a < u →
      ‖(scalar a).value ((u : ℂ) + Complex.I * v) 0 -
        ((scalar a).real_reference u 0 : ℂ)‖ ≤ C₀ * |v|) :
    ∀ a (z : ℂ), start a + 2 ≤ z.re →
      |z.im| ≤ min (1 / 2) ((scalar a).halfWidth / 8) →
      ‖deriv (scalar a).value z‖ ≤ C₁ + 2 * C₀ := by
  intro a z hz hzim
  let s := scalar a
  let r : ℝ := min 1 (s.halfWidth / 4)
  have hr : 0 < r := lt_min (by norm_num) (div_pos s.halfWidth_positive (by norm_num))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrw : r ≤ s.halfWidth / 4 := min_le_right _ _
  have hz1 := (le_min_iff.mp hzim).1
  have hzw := (le_min_iff.mp hzim).2
  have hzsmall : |z.im| ≤ r / 2 := by
    have : 2 * |z.im| ≤ r := le_min (by linarith) (by dsimp [s]; linarith)
    linarith
  have geometry (w : ℂ) (hw : ‖w - z‖ ≤ r) :
      start a < w.re ∧ |w.im| ≤ 2 * r ∧ |w.im| < s.halfWidth := by
    have hre : |w.re - z.re| ≤ r :=
      (Complex.abs_re_le_norm (w - z)).trans hw
    have him : |w.im - z.im| ≤ r :=
      (Complex.abs_im_le_norm (w - z)).trans hw
    have hheight : |w.im| ≤ r + |z.im| := by
      calc
        |w.im| = |(w.im - z.im) + z.im| := by congr 1; ring
        _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
        _ ≤ r + |z.im| := add_le_add him le_rfl
    have hstart : start a < w.re := by
      have := (abs_le.mp hre).1
      linarith
    refine ⟨hstart, by linarith, ?_⟩
    have := s.halfWidth_positive
    linarith
  have disk : Metric.closedBall z r ⊆ s.domain := by
    intro w hw
    have hg := geometry w (by simpa [dist_eq_norm] using hw)
    exact strip a w hg.1 hg.2.2
  have hd : DifferentiableOn ℂ (fun w => s.value w 0) s.domain := by
    intro w hw
    exact ((differentiableAt_pi.mp (s.holomorphic w hw).differentiableAt) 0).differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := (C₁ + 2 * C₀) * r) hr
    ((hd.diffContOnCl_ball disk).sub_const (s.real_reference z.re 0 : ℂ))
  have hcircle : ∀ w ∈ Metric.sphere z r,
      ‖s.value w 0 - (s.real_reference z.re 0 : ℂ)‖ ≤ (C₁ + 2 * C₀) * r := by
    intro w hw
    have hnorm : ‖w - z‖ ≤ r := (mem_sphere_iff_norm.mp hw).le
    have hg := geometry w hnorm
    have hmem := strip a w hg.1 hg.2.2
    have heq : (w.re : ℂ) + Complex.I * w.im = w := by
      simpa [mul_comm] using Complex.re_add_im w
    have hcomp := comparison a w.re w.im (by simpa [heq] using hmem) hg.1
    rw [heq] at hcomp
    have href := RelativeStripDerivativeProof.reference_sub_le s (start a) C₁
      (strip a) (real_jet_bound a) (by linarith : start a < z.re) hg.1
    have hre : |w.re - z.re| ≤ r :=
      (Complex.abs_re_le_norm (w - z)).trans hnorm
    calc
      ‖s.value w 0 - (s.real_reference z.re 0 : ℂ)‖ ≤
          ‖s.value w 0 - (s.real_reference w.re 0 : ℂ)‖ +
          ‖(s.real_reference w.re 0 : ℂ) - (s.real_reference z.re 0 : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₀ * |w.im| + C₁ * |w.re - z.re| := add_le_add hcomp href
      _ ≤ C₀ * (2 * r) + C₁ * r :=
        add_le_add (mul_le_mul_of_nonneg_left hg.2.1 hC₀)
          (mul_le_mul_of_nonneg_left hre hC₁)
      _ = (C₁ + 2 * C₀) * r := by ring
  have hcoord : ‖deriv (fun w => s.value w 0) z‖ ≤ C₁ + 2 * C₀ := by
    have hb := hcauchy hcircle
    simpa only [deriv_sub_const, mul_div_cancel_right₀ _ hr.ne'] using hb
  have hzmem : z ∈ s.domain := disk (Metric.mem_closedBall_self hr.le)
  rw [deriv_pi (differentiableAt_pi.mp (s.holomorphic z hzmem).differentiableAt)]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C₁ + 2 * C₀)).mpr
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  simpa [hj] using hcoord

end Hilbert16.OrdinaryPacketPackages
