import Mathlib.Analysis.Complex.Liouville
/-!
# Cauchy estimate for Taylor coefficients on a closed disk

A function complex differentiable at every point of the closed disk of radius `ρ` about `0` and bounded by
`C` there has Taylor coefficients at `0` bounded by `C ρ^{-j}`. Source: `08-mixed.tex:1024–1029` (Cauchy on the
detuning disk).
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- Proof sketch. The function is `DiffContOnCl ℂ f (Metric.ball 0 ρ)`: differentiable on the open ball
(`DifferentiableAt.differentiableWithinAt` at points of `Metric.ball_subset_closedBall`) and continuous on its
closure (`Metric.closure_ball_subset_closedBall`, `DifferentiableAt.continuousAt.continuousWithinAt`). Apply
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ` with the bound on the sphere
(`Metric.sphere_subset_closedBall`): `‖iteratedDeriv j f 0‖ ≤ j! * C / ρ ^ j`. Divide by `j! > 0`
(`norm_div`, `Complex.norm_natCast`, `div_le_iff₀`) and rewrite `C / ρ ^ j = C * ρ⁻¹ ^ j` (`inv_pow`). -/
theorem fastCutoffTail_cauchy_coeff {f : ℂ → ℂ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, DifferentiableAt ℂ f z)
    (hC : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ C) (j : ℕ) :
    ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ C * ρ⁻¹ ^ j := by
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ) :=
    fun z hz => (hf z hz).differentiableWithinAt
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) ρ) :=
    (hdiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hbound : ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * C / ρ ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hd
      (fun z hz => hC z (Metric.sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * C / ρ ^ j := hbound
    _ = C * ρ⁻¹ ^ j * (j.factorial : ℝ) := by rw [inv_pow]; ring

end Hilbert16.MixedLayers
