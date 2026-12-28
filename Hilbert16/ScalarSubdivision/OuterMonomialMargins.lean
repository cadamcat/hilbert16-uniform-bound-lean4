import Hilbert16.ScalarSubdivision.OuterTaylorJets
/-! # Fixed outer monomial margins before final state restrictions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

/-- The far ratio and the small state radius are fixed before selecting
any point or imposing lower jet thresholds. Source: 09-subdivision.tex:470–477. -/
theorem exists_outer_monomial_margins (m : ℕ) {R M ε : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < δ ∧ δ < R / 4 ∧
      5 * ((m : ℝ) * ρ + 2 * δ * M) < ε := by
  let ρ := min 1 (ε / (40 * ((m : ℝ) + 1)))
  let δ := min (R / 8) (ε / (80 * (M + 1)))
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hM' : 0 < M + 1 := by linarith
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hρbound : ρ * (40 * ((m : ℝ) + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδbound : δ * (80 * (M + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ρ, δ, hρ, min_le_left _ _, hδ, ?_, ?_⟩
  · have h := min_le_left (R / 8) (ε / (80 * (M + 1)))
    change δ ≤ R / 8 at h
    linarith
  · nlinarith

theorem outer_scale_bound_of_far {S s K H ρ r : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hcomparison : S ≤ K * s) (hH : 2 * K ≤ ρ * H) (hfar : H * s ≤ r) :
    S ≤ ρ * r / 2 := by
  have h1 := mul_le_mul_of_nonneg_right hH hs
  have h2 := mul_le_mul_of_nonneg_left hfar hρ
  nlinarith

theorem exists_outer_threshold {K ρ : ℝ} (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ H : ℝ, 1 < H ∧ 2 * K ≤ ρ * H := by
  refine ⟨2 * K / ρ + 2, ?_, ?_⟩
  · have hnonneg : 0 ≤ 2 * K / ρ := by positivity
    linarith
  · have hcancel : ρ * (2 * K / ρ) = 2 * K := by field_simp
    nlinarith

#print axioms exists_outer_monomial_margins
#print axioms outer_scale_bound_of_far
#print axioms exists_outer_threshold

end Hilbert16.ScalarSubdivision
