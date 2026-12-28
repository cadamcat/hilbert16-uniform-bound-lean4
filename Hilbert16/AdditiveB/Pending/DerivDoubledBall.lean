import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
/-! # Cauchy bound for the derivative from a doubled disk -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric

/- Proof sketch. For `u ∈ ball c r`, `closedBall u r ⊆ ball c (2 r)` fails only on the boundary;
use instead `sphere u r ⊆ ball c (2 r)` and `closedBall u r ⊆ ball c (2 r)`:
`dist z c ≤ dist z u + dist u c < r + r`. So `g` is `DiffContOnCl` on `ball u r`
(`DifferentiableOn.diffContOnCl` with `closure_ball`), and
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` gives `‖deriv g u‖ ≤ B / r`. -/
/-- A function holomorphic and bounded by `B` on the disk of radius `2 r` has derivative at
most `B / r` on the disk of radius `r`. Source: `06-additive.tex:357–364,425–430`. -/
theorem norm_deriv_le_of_doubled_ball {g : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c (2 * r))) (hB : ∀ u ∈ ball c (2 * r), ‖g u‖ ≤ B)
    {u : ℂ} (hu : u ∈ ball c r) : ‖deriv g u‖ ≤ B / r := by
  have hsub : closedBall u r ⊆ ball c (2 * r) := by
    intro z hz
    refine Metric.mem_ball.2 (lt_of_le_of_lt (dist_triangle z u c) ?_)
    rw [two_mul]
    exact add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hz) (Metric.mem_ball.1 hu)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball hsub) fun z hz => hB z (hsub (sphere_subset_closedBall hz))

end Hilbert16.AdditiveB
