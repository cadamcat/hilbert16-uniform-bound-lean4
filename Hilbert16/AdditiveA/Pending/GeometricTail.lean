import Mathlib.Analysis.SpecificLimits.Basic
/-! # A geometric tail -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. `K x ^ (m + 2) = (K x ^ 2) x ^ m`; `summable_geometric_of_lt_one` (`x < 1`)
and `tsum_geometric_of_lt_one` give the sum `K x ^ 2 / (1 - x) ≤ K (1/4) / (1/2) ≤ K`
(`Summable.mul_left`, `tsum_mul_left`). -/
/-- A geometric series of ratio at most one half starting at the square. -/
theorem geometric_tail_le {K x : ℝ} (hK : 0 ≤ K) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Summable (fun m : ℕ => K * x ^ (m + 2)) ∧ (∑' m : ℕ, K * x ^ (m + 2)) ≤ K := by
  have hx_lt_one : x < 1 := hx.trans_lt (by norm_num)
  have h_geom : Summable (fun m : ℕ => x ^ m) := summable_geometric_of_lt_one hx0 hx_lt_one
  have h_term (m : ℕ) : K * x ^ (m + 2) = (K * x ^ 2) * x ^ m := by
    calc
      K * x ^ (m + 2) = K * (x ^ m * x ^ 2) := by rw [pow_add]
      _ = (K * x ^ 2) * x ^ m := by ring
  have h_fun : (fun m : ℕ => K * x ^ (m + 2)) = (fun m : ℕ => (K * x ^ 2) * x ^ m) := by
    ext m
    exact h_term m
  have h_summable : Summable (fun m : ℕ => K * x ^ (m + 2)) := by
    rw [h_fun]
    exact h_geom.mul_left (K * x ^ 2)
  refine ⟨h_summable, ?_⟩
  rw [h_fun]
  rw [tsum_mul_left]
  rw [tsum_geometric_of_lt_one hx0 hx_lt_one]
  rw [← div_eq_mul_inv]
  have hpos : 0 < 1 - x := by linarith
  rw [div_le_iff₀ hpos]
  have hx_sq : x ^ 2 ≤ 1 - x := by
    have : x * x ≤ (1 / 2) * x := mul_le_mul_of_nonneg_right hx hx0
    nlinarith
  nlinarith

end Hilbert16.AdditiveA
