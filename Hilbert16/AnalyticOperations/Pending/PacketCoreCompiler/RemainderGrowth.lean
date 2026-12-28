import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
/-! # Taylor depth and finite exponential derivative losses -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

/-- Exponential increment smallness pays the finite growth of the real
input derivatives with the exact remaining Taylor power. -/
theorem power_exponential_growth (N r : ℕ) {K c L T a : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hinc : a ≤ Real.exp (-c * T)) :
    K * a ^ (N - r) * Real.exp (L * T) ^ r ≤
      K * Real.exp (-(c * ((N - r : ℕ) : ℝ) - L * (r : ℝ)) * T) := by
  calc
    _ ≤ K * Real.exp (-c * T) ^ (N - r) * Real.exp (L * T) ^ r := by gcongr
    _ = _ := by
      simp only [← Real.exp_nat_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring

/-- The Taylor depth is chosen from the positive gap and the finite
requested growth losses, before its coefficient constants are known. -/
theorem exists_taylor_depth {c : ℝ} (hc : 0 < c) (L budget : ℝ) (r : ℕ) :
    ∃ N : ℕ, r < N ∧ budget + L * (r : ℝ) + 1 ≤ c * ((N - r : ℕ) : ℝ) := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((budget + L * (r : ℝ) + 1) / c)
  refine ⟨r + q + 1, by omega, ?_⟩
  rw [show r + q + 1 - r = q + 1 by omega, Nat.cast_add, Nat.cast_one]
  have hq' := (div_lt_iff₀ hc).mp hq
  nlinarith

/-- After its depth is fixed, any finite prefactor is absorbed by a
single nonnegative lower threshold on the owning scale. -/
theorem exists_exponential_prefactor_threshold (K budget : ℝ) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      K * Real.exp (-(budget + 1) * T) ≤ Real.exp (-budget * T) := by
  refine ⟨max (Real.log (max K 1)) 0, le_max_right _ _, ?_⟩
  intro T hT
  have hp : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK : K ≤ Real.exp T := by
    calc
      K ≤ max K 1 := le_max_left _ _
      _ = Real.exp (Real.log (max K 1)) := (Real.exp_log hp).symm
      _ ≤ Real.exp T := Real.exp_le_exp.mpr ((le_max_left _ _).trans hT)
  calc
    _ ≤ Real.exp T * Real.exp (-(budget + 1) * T) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A finite differentiated remainder achieves any requested exponential
precision after one depth and one threshold. Its coefficient may depend
on that selected depth; it never forces the depth to be chosen again. -/
theorem exists_eventual_power_decay {c : ℝ} (hc : 0 < c) (L budget : ℝ) (r : ℕ)
    (K : ℕ → ℝ) (hK : ∀ N, 0 ≤ K N) :
    ∃ N : ℕ, r < N ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ a : ℝ, 0 ≤ a → a ≤ Real.exp (-c * T) →
        K N * a ^ (N - r) * Real.exp (L * T) ^ r ≤ Real.exp (-budget * T) := by
  obtain ⟨N, hr, hmargin⟩ := exists_taylor_depth hc L budget r
  obtain ⟨T₀, hT₀, hthreshold⟩ := exists_exponential_prefactor_threshold (K N) budget
  refine ⟨N, hr, T₀, hT₀, ?_⟩
  intro T hT a ha hinc
  have hTpos : 0 ≤ T := hT₀.trans hT
  calc
    _ ≤ K N * Real.exp (-(c * ((N - r : ℕ) : ℝ) - L * (r : ℝ)) * T) :=
      power_exponential_growth N r (hK N) ha hinc
    _ ≤ K N * Real.exp (-(budget + 1) * T) := by
      apply mul_le_mul_of_nonneg_left _ (hK N)
      apply Real.exp_le_exp.mpr
      nlinarith
    _ ≤ _ := hthreshold T hT

end Hilbert16.AnalyticOperations.ArgumentTaylor
