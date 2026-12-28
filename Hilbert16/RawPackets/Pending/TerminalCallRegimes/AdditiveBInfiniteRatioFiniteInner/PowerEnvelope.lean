import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Exponential envelopes for signed endpoint powers

Polynomial growth in distance from an endpoint is absorbed by half of the
fixed fast exponential. The constant depends on the requested power.
Source: 06-additive.tex:146–168; 10-terminal.tex:1002–1005.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter
open scoped Topology

private theorem bounded_power_half_exp (N : ℝ) (hN : 0 ≤ N) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → R ^ N * Real.exp (-R / 4) ≤ K := by
  have hdecay : Tendsto (fun R : ℝ => R ^ N * Real.exp (-R / 4)) atTop (𝓝 0) := by
    have heq : (fun R : ℝ => R ^ N * Real.exp (-R / 4)) =
        (fun R : ℝ => R ^ N * Real.exp (-(1 / 4) * R)) := by
      funext R
      apply congrArg (fun z : ℝ => R ^ N * Real.exp z)
      ring
    rw [heq]
    exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (1 / 4) (by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds zero_lt_one))
  let X := max X₀ 1
  let K := max (X ^ N) 1
  refine ⟨K, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro R hR
  by_cases hRX : R ≤ X
  · have hpow : R ^ N ≤ X ^ N := Real.rpow_le_rpow (by linarith) hRX hN
    have he : Real.exp (-R / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      R ^ N * Real.exp (-R / 4) ≤ X ^ N * Real.exp (-R / 4) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ X ^ N := mul_le_of_le_one_right (Real.rpow_nonneg (by dsimp [X]; positivity) _) he
      _ ≤ K := le_max_left _ _
  · exact (hX₀ R ((le_max_left X₀ 1).trans (le_of_not_ge hRX))).le.trans (le_max_right _ _)

/-- Bounds for a positive ratio and its reciprocal control either sign of
its power, with a constant independent of the endpoint distance. -/
theorem endpoint_power_envelope (r : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t v : ℝ, 0 ≤ t → 0 < v →
      v ≤ 2 + 2 * t → v⁻¹ ≤ 2 + 2 * t →
      v ^ r * Real.exp (-t) ≤ A * Real.exp (-t / 2) := by
  obtain ⟨K, hK, hbound⟩ := bounded_power_half_exp |r| (abs_nonneg r)
  refine ⟨K * Real.exp (1 / 2), mul_pos hK (Real.exp_pos _), ?_⟩
  intro t v ht hv hvu hvi
  have hp : v ^ r ≤ (2 + 2 * t) ^ |r| := by
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
      exact Real.rpow_le_rpow hv.le hvu hr
    · have hr : r ≤ 0 := (lt_of_not_ge hr).le
      rw [abs_of_nonpos hr]
      calc
        v ^ r = v⁻¹ ^ (-r) := by simpa using Real.rpow_neg_eq_inv_rpow v (-r)
        _ ≤ (2 + 2 * t) ^ (-r) := Real.rpow_le_rpow (inv_nonneg.mpr hv.le) hvi (neg_nonneg.mpr hr)
  have heq : Real.exp (-t) = Real.exp (-(2 + 2 * t) / 4) *
      Real.exp (1 / 2) * Real.exp (-t / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    v ^ r * Real.exp (-t) ≤ (2 + 2 * t) ^ |r| * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = ((2 + 2 * t) ^ |r| * Real.exp (-(2 + 2 * t) / 4)) *
        Real.exp (1 / 2) * Real.exp (-t / 2) := by rw [heq]; ring
    _ ≤ (K * Real.exp (1 / 2)) * Real.exp (-t / 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound _ (by linarith)) (Real.exp_pos _).le)
        (Real.exp_pos _).le

end Hilbert16.RawPackets.AdditiveBActionNormalization
