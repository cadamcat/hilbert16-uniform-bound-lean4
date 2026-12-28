import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
# Exponential growth over polynomial and affine losses

Source: 03-separation.tex:690–715.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- The exponential divided by a polynomial eventually dominates a polynomial
plus an affine function. -/
theorem exists_exp_div_pow_ge_poly_affine (a d K L B : ℝ) (N M : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      K * (1 + f) ^ M + L * f + B ≤ a * Real.exp f / (d * (1 + f) ^ N) := by
  obtain ⟨T1, hT1, h1⟩ := exists_exp_div_pow_ge_affine (a / 2) d L B N (by linarith) hd
  set K' := |K| + 1 with hK'
  have hK'pos : 0 < K' := by positivity
  obtain ⟨T2, hT2, h2⟩ := exists_exp_div_pow_ge_affine (a / 2) (d * K') 0 1 (N + M)
    (by linarith) (mul_pos hd hK'pos)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro f hf
  have hf1 := h1 f ((le_max_left _ _).trans hf)
  have hf2 := h2 f ((le_max_right _ _).trans hf)
  have hfpos : 0 < 1 + f := by linarith [hT1.trans ((le_max_left _ _).trans hf)]
  have hpowN : 0 < (1 + f) ^ N := pow_pos hfpos _
  have hpowM : 0 < (1 + f) ^ M := pow_pos hfpos _
  have hpoly : K * (1 + f) ^ M ≤ a / 2 * Real.exp f / (d * (1 + f) ^ N) := by
    have h2' : d * K' * (1 + f) ^ (N + M) ≤ a / 2 * Real.exp f := by
      rw [zero_mul, zero_add, le_div_iff₀ (by positivity), one_mul] at hf2
      exact hf2
    rw [le_div_iff₀ (by positivity)]
    have hKK : K ≤ K' := by rw [hK']; linarith [le_abs_self K]
    calc K * (1 + f) ^ M * (d * (1 + f) ^ N) ≤ K' * (1 + f) ^ M * (d * (1 + f) ^ N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK hpowM.le) (by positivity)
      _ = d * K' * (1 + f) ^ (N + M) := by rw [pow_add]; ring
      _ ≤ _ := h2'
  have hsplit : a / 2 * Real.exp f / (d * (1 + f) ^ N) + a / 2 * Real.exp f / (d * (1 + f) ^ N) =
      a * Real.exp f / (d * (1 + f) ^ N) := by ring
  linarith

/-- A quantity bounded by another plus a logarithmic term in itself is at most
twice the other plus a constant. -/
theorem le_two_mul_add_of_le_add_log {x y E : ℝ} (N : ℕ) (hx : 0 ≤ x)
    (h : x ≤ y + E + (N + 1 : ℝ) * Real.log (1 + x)) :
    x ≤ 2 * y + 2 * E + 1 + 2 * (N + 1 : ℝ) * Real.log (2 * (N + 1 : ℝ)) := by
  have hN : (0 : ℝ) < 2 * (N + 1 : ℝ) := by positivity
  have hlog : Real.log (1 + x) ≤ (1 + x) / (2 * (N + 1 : ℝ)) + Real.log (2 * (N + 1 : ℝ)) := by
    have h1 : Real.log ((1 + x) / (2 * (N + 1 : ℝ))) ≤ (1 + x) / (2 * (N + 1 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by linarith) hN.ne'] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (N + 1 : ℝ) by positivity)
  have heq : (N + 1 : ℝ) * ((1 + x) / (2 * (N + 1 : ℝ))) = (1 + x) / 2 := by
    field_simp
  rw [mul_add, heq] at hmul
  linarith

end Hilbert16.PackageProofs.SourceRatios
