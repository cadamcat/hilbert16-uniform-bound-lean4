import Mathlib.Analysis.ODE.Gronwall
/-! # Gronwall's inequality on an interval in a clean form -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

private lemma exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have h2 : (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  have h3 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h3] at h2
  linarith

private lemma gronwallBound_le_add_mul_exp (δ : ℝ) {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · subst hK0
    rw [gronwallBound_K0]
    simp only [zero_mul, Real.exp_zero, mul_one, le_refl]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    have hu := exp_sub_one_le_mul_exp (K * x)
    have hu2 : ε * (Real.exp (K * x) - 1) ≤ ε * ((K * x) * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left hu hε
    have hdiv : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
      calc ε * (Real.exp (K * x) - 1)
        _ ≤ ε * ((K * x) * Real.exp (K * x)) := hu2
        _ = (ε * x * Real.exp (K * x)) * K := by ring
    calc δ * Real.exp (K * x) + ε / K * (Real.exp (K * x) - 1)
      _ ≤ δ * Real.exp (K * x) + ε * x * Real.exp (K * x) := by linarith [hdiv]
      _ = (δ + ε * x) * Real.exp (K * x) := by ring

/- Proof sketch. `norm_le_gronwallBound_of_norm_deriv_right_le` (continuity on `Icc a b` and
right derivatives from `hf`) gives `‖f b‖ ≤ gronwallBound ‖f a‖ K β (b - a)`; and
`gronwallBound δ K ε x ≤ (δ + ε x) exp (K x)` for `K, x ≥ 0` (for `K = 0` it is `δ + ε x`; for
`K > 0`, `(exp (K x) - 1) / K ≤ x exp (K x)` by the mean value theorem or
`Real.add_one_le_exp`). -/
/-- If `‖f'‖ ≤ K ‖f‖ + β` on `[a, b]`, then
`‖f b‖ ≤ (‖f a‖ + β (b - a)) exp (K (b - a))`. -/
theorem norm_le_of_norm_deriv_le_add {f F : ℝ → ℂ} {a b K β : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hβ : 0 ≤ β) (hf : ∀ s ∈ Icc a b, HasDerivAt f (F s) s)
    (hle : ∀ s ∈ Icc a b, ‖F s‖ ≤ K * ‖f s‖ + β) :
    ‖f b‖ ≤ (‖f a‖ + β * (b - a)) * Real.exp (K * (b - a)) := by
  have hcont : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt f (F x) (Ici x) x :=
    fun x hx => (hf x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico a b, ‖F x‖ ≤ K * ‖f x‖ + β :=
    fun x hx => hle x ⟨hx.1, hx.2.le⟩
  have hgb := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv le_rfl hbound b ⟨hab, le_rfl⟩
  exact hgb.trans (gronwallBound_le_add_mul_exp ‖f a‖ hK hβ)

end Hilbert16.AdditiveA

