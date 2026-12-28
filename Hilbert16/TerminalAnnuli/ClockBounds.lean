import Hilbert16.TerminalAnnuli.ActualDecay
import Hilbert16.TerminalAnnuli.ActualDisplacement
/-!
# Estimates for logarithmic passages with separated profile rates

Let `W' = A F` on a clock interval, with profiles
`X_j = χ_j exp(a_j θ + β_j W)` split into left profiles of rate at most `-m`
and right profiles of rate at least `m`. If `|β_j A| |F - 1| ≤ m/2`, left
profiles decay from the left end of any subinterval and right profiles from
its right end, at rate `m/2`; if moreover `|F - 1| ≤ K ‖X‖`, the state
differs from the drift by a multiple of the end amplitudes, uniformly in the
length of the subinterval.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set

variable {r : ℕ}

/-- Profiles along a clock-time state function. -/
def clockProfiles (a β χ : Fin r → ℝ) (W : ℝ → ℝ) (ϑ : ℝ) : Fin r → ℝ :=
  fun j => χ j * Real.exp (a j * ϑ + β j * W ϑ)

section Estimates

variable (a β χ : Fin r → ℝ) (W Fv : ℝ → ℝ) (A m ε₀ K θa θb : ℝ) (left : Finset (Fin r))

theorem clockProfile_abs (ϑ : ℝ) (j : Fin r) :
    |clockProfiles a β χ W ϑ j| = |χ j| * Real.exp (a j * ϑ + β j * W ϑ) := by
  simp [clockProfiles, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Left profiles decay from the left end of a subinterval. -/
theorem left_decay_sub (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀) (j : Fin r) (hρ : a j + β j * A ≤ -m)
    (hsmall : |β j * A| * ε₀ ≤ m / 2) {s t : ℝ} (hs : θa ≤ s) (hst : s ≤ t) (ht : t ≤ θb) :
    |clockProfiles a β χ W t j| ≤ |clockProfiles a β χ W s j| * Real.exp (-(m / 2) * (t - s)) := by
  have hsub : Icc s t ⊆ Icc θa θb := Icc_subset_Icc hs ht
  have h := left_profile_decay (W := W) (Fv := Fv) (A := A) (a := a j) (β := β j) (ε₀ := ε₀)
    (m := m) (θL := s) (θR := t) (fun ϑ hϑ => hW ϑ (hsub hϑ)) (fun ϑ hϑ => hF ϑ (hsub hϑ)) hρ
    hsmall t ⟨hst, le_rfl⟩
  rw [clockProfile_abs, clockProfile_abs, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith

/-- Right profiles decay from the right end of a subinterval. -/
theorem right_decay_sub (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀) (j : Fin r) (hρ : m ≤ a j + β j * A)
    (hsmall : |β j * A| * ε₀ ≤ m / 2) {s t : ℝ} (hs : θa ≤ s) (hst : s ≤ t) (ht : t ≤ θb) :
    |clockProfiles a β χ W s j| ≤ |clockProfiles a β χ W t j| * Real.exp (-(m / 2) * (t - s)) := by
  have hsub : Icc s t ⊆ Icc θa θb := Icc_subset_Icc hs ht
  have h := right_profile_decay (W := W) (Fv := Fv) (A := A) (a := a j) (β := β j) (ε₀ := ε₀)
    (m := m) (θL := s) (θR := t) (fun ϑ hϑ => hW ϑ (hsub hϑ)) (fun ϑ hϑ => hF ϑ (hsub hϑ)) hρ
    hsmall s ⟨le_rfl, hst⟩
  rw [clockProfile_abs, clockProfile_abs, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith

/-- Displacement on a subinterval, from domination of the factor deviation by
the profile norm. -/
theorem displacement_sub (hm : 0 < m) (hK : 0 ≤ K)
    (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀)
    (hFK : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ K * ‖clockProfiles a β χ W ϑ‖)
    (hρL : ∀ j ∈ left, a j + β j * A ≤ -m) (hρR : ∀ j ∉ left, m ≤ a j + β j * A)
    (hsmall : ∀ j, |β j * A| * ε₀ ≤ m / 2) {s t : ℝ} (hs : θa ≤ s) (hst : s ≤ t) (ht : t ≤ θb) :
    |W t - W s - A * (t - s)| ≤
      |A| * K * ((∑ j ∈ left, |clockProfiles a β χ W s j|) +
        (∑ j ∈ leftᶜ, |clockProfiles a β χ W t j|)) * (2 / m) := by
  have hsub : Icc s t ⊆ Icc θa θb := Icc_subset_Icc hs ht
  apply displacement_bound (Fv := Fv) hm hK (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun ϑ hϑ => hW ϑ (hsub hϑ))
  · intro ϑ hϑ
    refine (hFK ϑ (hsub hϑ)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hnorm : ‖clockProfiles a β χ W ϑ‖ ≤ ∑ j, |clockProfiles a β χ W ϑ j| := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |clockProfiles a β χ W ϑ j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    refine hnorm.trans ?_
    rw [← Finset.sum_add_sum_compl left]
    apply add_le_add
    · rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact left_decay_sub a β χ W Fv A m ε₀ θa θb hW hF j (hρL j hj) (hsmall j) hs
        hϑ.1 (hϑ.2.trans ht)
    · rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ∉ left := Finset.mem_compl.mp hj
      have h := right_decay_sub a β χ W Fv A m ε₀ θa θb hW hF j (hρR j hj') (hsmall j)
        (hs.trans hϑ.1) hϑ.2 ht
      calc |clockProfiles a β χ W ϑ j| ≤ |clockProfiles a β χ W t j| *
            Real.exp (-(m / 2) * (t - ϑ)) := h
        _ = |clockProfiles a β χ W t j| * Real.exp (-(m / 2) * (t - ϑ)) := rfl
  · exact ⟨hst, le_rfl⟩

end Estimates

#print axioms left_decay_sub
#print axioms displacement_sub

end Hilbert16.TerminalAnnuli
