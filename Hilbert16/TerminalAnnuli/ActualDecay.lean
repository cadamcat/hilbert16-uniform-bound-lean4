import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalAnnuli.LogTransfer
/-!
# Exponential decay of actual profiles along logarithmic passages

Along an actual passage `W' = A F(X)` with `|F - 1| ≤ ε₀`, the logarithm of
each profile `X_j = χ_j exp(a_j θ + β_j W)` has derivative within
`|β_j A| ε₀` of the rate `ρ_j = a_j + β_j A`. A profile with rate at most
`-m` therefore decays at rate `m/2` from the left end, and one with rate at
least `m` decays at rate `m/2` from the right end, as soon as
`|β_j A| ε₀ ≤ m/2`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set

/-- A function whose derivative is at most `-c` decreases at least linearly. -/
theorem le_of_deriv_le_neg {g g' : ℝ → ℝ} {α β c : ℝ}
    (hg : ∀ ϑ ∈ Icc α β, HasDerivAt g (g' ϑ) ϑ) (hb : ∀ ϑ ∈ Icc α β, g' ϑ ≤ -c) :
    ∀ ϑ ∈ Icc α β, g ϑ ≤ g α - c * (ϑ - α) := by
  have hgc : ContinuousOn g (Icc α β) := fun ϑ hϑ => (hg ϑ hϑ).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun ϑ => g α - c * (ϑ - α)) (Icc α β) :=
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hB' : ∀ ϑ ∈ Ico α β, HasDerivWithinAt (fun ϑ => g α - c * (ϑ - α)) (-c) (Ici ϑ) ϑ := by
    intro ϑ _
    have h := ((hasDerivAt_id ϑ).sub_const α).const_mul c
    have h2 := h.const_sub (g α)
    simp only [mul_one] at h2
    exact h2.hasDerivWithinAt
  exact image_le_of_deriv_right_le_deriv_boundary hgc
    (fun ϑ hϑ => (hg ϑ (Ico_subset_Icc_self hϑ)).hasDerivWithinAt) (by simp) hB hB'
    (fun ϑ hϑ => hb ϑ (Ico_subset_Icc_self hϑ))

/-- A function whose derivative is at least `c` increases at least linearly up
to the right end. -/
theorem le_of_deriv_ge {g g' : ℝ → ℝ} {α β c : ℝ}
    (hg : ∀ ϑ ∈ Icc α β, HasDerivAt g (g' ϑ) ϑ) (hb : ∀ ϑ ∈ Icc α β, c ≤ g' ϑ) :
    ∀ ϑ ∈ Icc α β, g ϑ ≤ g β - c * (β - ϑ) := by
  -- reflect the interval
  have hg' : ∀ s ∈ Icc (-β) (-α), HasDerivAt (fun s => g (-s)) (-g' (-s)) s := by
    intro s hs
    have h := (hg (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
    rw [mul_neg_one] at h
    exact h
  have hb' : ∀ s ∈ Icc (-β) (-α), -g' (-s) ≤ -c := fun s hs =>
    neg_le_neg (hb (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  intro ϑ hϑ
  have h := le_of_deriv_le_neg hg' hb' (-ϑ) ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩
  simp only [neg_neg] at h
  linarith

/-- The log-rate of an actual profile is close to its model rate. -/
theorem profile_rate_bounds {Fv A a β ε₀ : ℝ} (hF : |Fv - 1| ≤ ε₀) :
    |(a + β * (A * Fv)) - (a + β * A)| ≤ |β * A| * ε₀ := by
  have : (a + β * (A * Fv)) - (a + β * A) = β * A * (Fv - 1) := by ring
  rw [this, abs_mul]
  exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)

/-- Left profiles decay from the left end. -/
theorem left_profile_decay {W : ℝ → ℝ} {Fv : ℝ → ℝ} {A a β ε₀ m θL θR : ℝ}
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (A * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θL θR, |Fv ϑ - 1| ≤ ε₀) (hρ : a + β * A ≤ -m)
    (hsmall : |β * A| * ε₀ ≤ m / 2) :
    ∀ ϑ ∈ Icc θL θR, a * ϑ + β * W ϑ ≤ (a * θL + β * W θL) - m / 2 * (ϑ - θL) := by
  apply le_of_deriv_le_neg (g' := fun ϑ => a + β * (A * Fv ϑ))
  · intro ϑ hϑ
    have h := ((hasDerivAt_id ϑ).const_mul a).add ((hW ϑ hϑ).const_mul β)
    rw [mul_one] at h
    exact h
  · intro ϑ hϑ
    have h := profile_rate_bounds (A := A) (a := a) (β := β) (hF ϑ hϑ)
    have h2 := (abs_le.mp h).2
    linarith

/-- Right profiles decay from the right end. -/
theorem right_profile_decay {W : ℝ → ℝ} {Fv : ℝ → ℝ} {A a β ε₀ m θL θR : ℝ}
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (A * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θL θR, |Fv ϑ - 1| ≤ ε₀) (hρ : m ≤ a + β * A)
    (hsmall : |β * A| * ε₀ ≤ m / 2) :
    ∀ ϑ ∈ Icc θL θR, a * ϑ + β * W ϑ ≤ (a * θR + β * W θR) - m / 2 * (θR - ϑ) := by
  apply le_of_deriv_ge (g' := fun ϑ => a + β * (A * Fv ϑ))
  · intro ϑ hϑ
    have h := ((hasDerivAt_id ϑ).const_mul a).add ((hW ϑ hϑ).const_mul β)
    rw [mul_one] at h
    exact h
  · intro ϑ hϑ
    have h := profile_rate_bounds (A := A) (a := a) (β := β) (hF ϑ hϑ)
    have h2 := (abs_le.mp h).1
    linarith

#print axioms le_of_deriv_le_neg
#print axioms left_profile_decay
#print axioms right_profile_decay

end Hilbert16.TerminalAnnuli
