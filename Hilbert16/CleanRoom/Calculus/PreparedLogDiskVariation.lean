import Hilbert16.CleanRoom.Calculus.ComparisonStripBackgrounds
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
/-! # Variation of a prepared logarithm inside a complex disk -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- On the concentric half-disk the variation of a bounded holomorphic
determination is at most its displacement times a uniform first Cauchy
bound. This bound allows later logarithms to be exponentiated on the
smaller disks used by their dependent rows. Source: `02-flags.tex:508–529`. -/
theorem norm_log_displacement_of_closedBall {L : ℂ → ℂ} {center z : ℂ} {r bound : ℝ}
    (radius : 0 < r) (analytic : AnalyticOnNhd ℂ L (closedBall center r))
    (size : ∀ w ∈ closedBall center r, ‖L w‖ ≤ bound)
    (zInside : z ∈ closedBall center (r / 2)) :
    ‖L z - L center‖ ≤ (bound / (r / 2)) * ‖z - center‖ := by
  have covers (w : ℂ) (hw : w ∈ closedBall center (r / 2)) :
      closedBall w (r / 2) ⊆ closedBall center r := by
    intro x hx
    apply mem_closedBall.mpr
    have triangle := dist_triangle x w center
    exact triangle.trans (by linarith only [mem_closedBall.mp hx, mem_closedBall.mp hw])
  have derivative (w : ℂ) (hw : w ∈ closedBall center (r / 2)) :
      HasDerivWithinAt L (deriv L w) (closedBall center (r / 2)) w := by
    have diff := (analytic w (covers w hw (mem_closedBall_self (half_pos radius).le))).differentiableAt
    exact diff.hasDerivAt.hasDerivWithinAt
  have speed (w : ℂ) (hw : w ∈ closedBall center (r / 2)) :
      ‖deriv L w‖ ≤ bound / (r / 2) := by
    have cauchy := norm_iteratedDeriv_le_of_closedBall (half_pos radius)
      ((analytic.mono (covers w hw)).differentiableOn)
      (fun x hx => size x (covers w hw hx)) 1
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using cauchy
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le derivative speed (convex_closedBall _ _)
    (mem_closedBall_self (half_pos radius).le) zInside

/-- A dependent row or signed difference with the same positive leading
scale stays bounded on a disk where each active later logarithm's real
part is at most one above the leading real logarithm. Source:
`02-flags.tex:419–424,508–518`. -/
theorem norm_affineLog_on_preparedDisk {m : ℕ} (coefficient : Fin m → ℝ)
    (logs : Fin m → ℂ) (background : ℂ) {a f g : ℝ} (ha : 0 < a)
    (leading : a * Real.exp f / 4 ≤ g) (ordinary : ‖background‖ ≤ g)
    (later : ∀ i, coefficient i ≠ 0 → (logs i).re ≤ f + 1) :
    ‖∑ i, (coefficient i : ℂ) * Complex.exp (logs i) + background‖ ≤
      (1 + 4 * Real.exp 1 * (∑ i, |coefficient i|) / a) * g := by
  have term (i : Fin m) :
      ‖(coefficient i : ℂ) * Complex.exp (logs i)‖ ≤ |coefficient i| * Real.exp (f + 1) := by
    by_cases zero : coefficient i = 0
    · simp [zero]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (later i zero)) (abs_nonneg _)
  have sumNonneg : 0 ≤ ∑ i, |coefficient i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have dominated : Real.exp f ≤ 4 * g / a := by
    apply (le_div_iff₀ ha).mpr
    linarith only [leading]
  calc
    _ ≤ ‖∑ i, (coefficient i : ℂ) * Complex.exp (logs i)‖ + ‖background‖ := norm_add_le _ _
    _ ≤ (∑ i, |coefficient i| * Real.exp (f + 1)) + g := by
      exact add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => term i)) ordinary
    _ = (Real.exp 1 * (∑ i, |coefficient i|)) * Real.exp f + g := by
      rw [← Finset.sum_mul, Real.exp_add]
      ring
    _ ≤ (Real.exp 1 * (∑ i, |coefficient i|)) * (4 * g / a) + g :=
      add_le_add (mul_le_mul_of_nonneg_left dominated (mul_nonneg (Real.exp_pos _).le sumNonneg)) le_rfl
    _ = _ := by ring

#print axioms norm_log_displacement_of_closedBall
#print axioms norm_affineLog_on_preparedDisk

end Hilbert16.CleanRoom
