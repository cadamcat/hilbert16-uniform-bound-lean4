import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! # Cauchy bound for the derivative on a disk -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric

/- Proof sketch. For `0 < r < ρ - ‖u - c‖` the closed disk `closedBall u r` lies in
`ball c ρ`; `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (with `f` differentiable on
the ball and continuous on the closed disk) gives `‖deriv f u‖ ≤ M / r`. Let
`r ↑ ρ - ‖u - c‖` (`le_of_forall_lt` / `ge_of_tendsto`). -/
/-- A function differentiable and bounded by `M` on a disk has derivative at
most `M / dist` at each point of the disk, where `dist` is the distance to the
boundary circle. -/
theorem norm_deriv_le_of_ball {f : ℂ → ℂ} {c : ℂ} {ρ M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c ρ)) (hM : ∀ v ∈ ball c ρ, ‖f v‖ ≤ M)
    {u : ℂ} (hu : u ∈ ball c ρ) : ‖deriv f u‖ ≤ M / (ρ - ‖u - c‖) := by
  have huρ : dist u c < ρ := Metric.mem_ball.mp hu
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (f u)) (hM u hu)
  let d : ℝ := ρ - ‖u - c‖
  have hd : 0 < d := by
    dsimp [d]
    simpa [dist_eq_norm] using sub_pos.mpr huρ
  have hcauchy : ∀ r : ℝ, 0 < r → r < d → ‖deriv f u‖ ≤ M / r := by
    intro r hr0 hrd
    have hclosed : closedBall u r ⊆ ball c ρ := by
      intro z hz
      have hzdist : dist z u ≤ r := Metric.mem_closedBall.mp hz
      apply Metric.mem_ball.mpr
      calc
        dist z c ≤ dist z u + dist u c := dist_triangle _ _ _
        _ ≤ r + dist u c := by linarith
        _ < ρ := by
          dsimp [d] at hrd
          linarith [show dist u c = ‖u - c‖ by exact dist_eq_norm _ _]
    have hsphere : ∀ z ∈ sphere u r, ‖f z‖ ≤ M := by
      intro z hz
      exact hM z (hclosed (sphere_subset_closedBall hz))
    rw [← Complex.cderiv_eq_deriv isOpen_ball hf hr0 hclosed]
    exact Complex.norm_cderiv_le hr0 hsphere
  have hresult : ‖deriv f u‖ ≤ M / d := by
    by_contra h
    have hratio : M / d < ‖deriv f u‖ := lt_of_not_ge h
    have hA : 0 < ‖deriv f u‖ :=
      lt_of_le_of_lt (div_nonneg hM_nonneg hd.le) hratio
    have hprod : M < ‖deriv f u‖ * d := by
      exact (div_lt_iff₀ hd).mp hratio
    have hM_div_A : M / ‖deriv f u‖ < d := by
      apply (div_lt_iff₀ hA).2
      simpa [mul_comm] using hprod
    let r : ℝ := (M / ‖deriv f u‖ + d) / 2
    have hr0 : 0 < r := by
      dsimp [r]
      positivity
    have hMAr : M / ‖deriv f u‖ < r := by
      dsimp [r]
      linarith
    have hrd : r < d := by
      dsimp [r]
      linarith
    have hbound := hcauchy r hr0 hrd
    have hquot : M / r < ‖deriv f u‖ := by
      apply (div_lt_iff₀ hr0).2
      have h' : M < r * ‖deriv f u‖ :=
        (div_lt_iff₀ hA).mp hMAr
      simpa [mul_comm] using h'
    exact (not_lt_of_ge hbound hquot)
  simpa [d] using hresult

end Hilbert16.AdditiveA
