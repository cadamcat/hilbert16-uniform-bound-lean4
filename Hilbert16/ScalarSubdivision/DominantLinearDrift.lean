import Hilbert16.ScalarSubdivision.CauchyJetBounds
/-! # First-jet bounds when the linear drift dominates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

/-- A bounded holomorphic field with a sufficiently dominant linear
drift has a uniform first-jet lower bound on the smaller disk.
Source: 09-subdivision.tex:511–515. -/
theorem dominant_linear_drift_derivative {G : ℂ → ℂ} {H M : ℝ} {γ : ℂ}
    (hH : 0 < H) (hG : AnalyticOnNhd ℂ G (Metric.ball 0 (2 * H)))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) (2 * H), ‖G w‖ ≤ M)
    (hdominates : M / (H / 4) ≤ ‖γ‖ / 2)
    {z : ℂ} (hz : ‖z‖ ≤ H) :
    ‖γ‖ / 2 ≤ ‖deriv (fun w => G w - γ * w) z‖ := by
  have hmem : z ∈ Metric.ball (0 : ℂ) (2 * H) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hderiv : ‖deriv G z‖ ≤ M / (H / 4) := by
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using
      cauchy_inner_jet_bound hH hG hbound (show ‖z‖ ≤ 3 * H / 2 by linarith) 1
  have hd : deriv (fun w => G w - γ * w) z = deriv G z - γ := by
    have heq : (G - fun y => γ * id y) = fun w => G w - γ * w := by
      funext w
      rfl
    have h := ((hG z hmem).differentiableAt.hasDerivAt.sub ((hasDerivAt_id z).const_mul γ)).deriv
    rw [heq, mul_one] at h
    exact h
  rw [hd]
  have htriangle : ‖γ‖ ≤ ‖deriv G z‖ + ‖deriv G z - γ‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (deriv G z) (deriv G z - γ)
  linarith

theorem dominant_linear_drift_upper {G : ℂ → ℂ} {A M β H : ℝ} {γ z : ℂ}
    (hM : 0 ≤ M) (hβ : 0 < β)
    (hbound : ‖G z‖ ≤ A * M) (hdominates : β * A ≤ ‖γ‖) (hz : ‖z‖ ≤ 2 * H) :
    ‖G z - γ * z‖ ≤ ‖γ‖ * (M / β + 2 * H) := by
  have hscale : A ≤ ‖γ‖ / β := (le_div_iff₀ hβ).mpr (by simpa only [mul_comm] using hdominates)
  calc
    _ ≤ ‖G z‖ + ‖γ‖ * ‖z‖ := by simpa only [norm_mul] using norm_sub_le (G z) (γ * z)
    _ ≤ A * M + ‖γ‖ * (2 * H) := add_le_add hbound (mul_le_mul_of_nonneg_left hz (norm_nonneg γ))
    _ ≤ (‖γ‖ / β) * M + ‖γ‖ * (2 * H) :=
      add_le_add (mul_le_mul_of_nonneg_right hscale hM) le_rfl
    _ = _ := by ring

#print axioms dominant_linear_drift_derivative
#print axioms dominant_linear_drift_upper

end Hilbert16.ScalarSubdivision
