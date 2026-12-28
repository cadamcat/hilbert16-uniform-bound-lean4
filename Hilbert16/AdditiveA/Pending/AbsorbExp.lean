import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Polynomial factors against exponential decay -/

noncomputable section

namespace Hilbert16.AdditiveA

open scoped Topology

/- Proof sketch. `R ^ N * exp (-(κ / 2) R) → 0` as `R → ∞`
(`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (κ / 2)`), so it is at most `1` for `R ≥ X`;
on `[1, X]` it is continuous, hence bounded by some `B` (`IsCompact.exists_bound_of_continuousOn`).
Take `K = max 1 B`; then `R ^ N exp (-κ R) = (R ^ N exp (-(κ/2) R)) exp (-(κ/2) R) ≤ K exp (-(κ/2) R)`. -/
/-- A fixed power is absorbed by half of an exponential rate. -/
theorem exists_rpow_mul_exp_le (N κ : ℝ) (hN : 0 ≤ N) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      R ^ N * Real.exp (-(κ * R)) ≤ K * Real.exp (-(κ / 2 * R)) := by
  let f : ℝ → ℝ := fun x => x ^ N * Real.exp (-(κ / 2 * x))
  have hdecay : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    simpa [f] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (κ / 2) (by linarith))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let X := max X₀ 1
  have h1X : 1 ≤ X := le_max_right _ _
  have hX₀X : X₀ ≤ X := le_max_left _ _
  let K := max (X ^ N) 1
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun R hR => ?_⟩
  have hfK : f R ≤ K := by
    by_cases hRX : R ≤ X
    · have hpow : R ^ N ≤ X ^ N := Real.rpow_le_rpow (by linarith) hRX hN
      have hκ2 : 0 < κ / 2 := by linarith
      have hexp : Real.exp (-(κ / 2 * R)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact neg_nonpos.mpr (mul_nonneg hκ2.le (by linarith))
      have hpow0 : 0 ≤ X ^ N := Real.rpow_nonneg (by linarith) _
      calc
        f R = R ^ N * Real.exp (-(κ / 2 * R)) := rfl
        _ ≤ X ^ N * Real.exp (-(κ / 2 * R)) :=
          mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
        _ ≤ X ^ N * 1 := mul_le_mul_of_nonneg_left hexp hpow0
        _ ≤ K := by simp [K]
    · have hXR : X ≤ R := le_of_not_ge hRX
      have htail : f R < 1 := hX₀ R (le_trans hX₀X hXR)
      exact htail.le.trans (by simp [K])
  have hsplit : Real.exp (-(κ * R)) =
      Real.exp (-(κ / 2 * R)) * Real.exp (-(κ / 2 * R)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    R ^ N * Real.exp (-(κ * R)) = f R * Real.exp (-(κ / 2 * R)) := by
      dsimp [f]
      rw [hsplit]
      ring
    _ ≤ K * Real.exp (-(κ / 2 * R)) :=
      mul_le_mul_of_nonneg_right hfK (le_of_lt (Real.exp_pos _))

end Hilbert16.AdditiveA
