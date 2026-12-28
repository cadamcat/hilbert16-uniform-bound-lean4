import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinNormalizationBounds
/-!
# Absorbing the two normalization losses at an old join

One small positive real-phase budget preserves a positive part of both
original exponential precisions.
Source: 03-separation.tex:291–294,1106–1114,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

/-- A single positive budget absorbs both multiplier losses, uniformly in
all nonnegative join costs. -/
theorem probe_two_term_join_decay (K B M A b d : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hb : 0 < b) (hd : 0 < d) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ J : ℝ, 0 ≤ J →
      K * Real.exp (-b * J) * Real.exp (A * η * J) +
        Real.exp (M * η * J) * (A * B * Real.exp ((2 * A * η - d) * J)) ≤
          (K + A * B) * Real.exp (-c * J) := by
  let β := min b d
  have hβ : 0 < β := lt_min hb hd
  let T := M + 2 * A + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let η := β / (2 * T)
  have hη : 0 < η := div_pos hβ (by positivity)
  have hbudget : T * η = β / 2 := by dsimp [η]; field_simp
  have hsmall : (M + 2 * A) * η ≤ β / 2 := by
    calc
      _ ≤ T * η := mul_le_mul_of_nonneg_right (by dsimp [T]; linarith) hη.le
      _ = _ := hbudget
  have hsmallA : A * η ≤ β / 2 := by
    calc
      _ ≤ (M + 2 * A) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ ≤ _ := hsmall
  refine ⟨η, β / 2, hη, half_pos hβ, ?_⟩
  intro J hJ
  have hfirst : -b + A * η ≤ -(β / 2) := by
    have := min_le_left b d
    change β ≤ b at this
    linarith
  have hsecond : (M + 2 * A) * η - d ≤ -(β / 2) := by
    have := min_le_right b d
    change β ≤ d at this
    linarith
  have hfirstJ := mul_le_mul_of_nonneg_right hfirst hJ
  have hsecondJ := mul_le_mul_of_nonneg_right hsecond hJ
  calc
    _ = K * Real.exp ((-b + A * η) * J) +
        (A * B) * Real.exp (((M + 2 * A) * η - d) * J) := by
      rw [show (-b + A * η) * J = -b * J + A * η * J by ring,
        show ((M + 2 * A) * η - d) * J = M * η * J + (2 * A * η - d) * J by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ K * Real.exp (-(β / 2) * J) +
        (A * B) * Real.exp (-(β / 2) * J) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfirstJ) hK)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsecondJ) (mul_nonneg hA hB))
    _ = _ := by ring

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
