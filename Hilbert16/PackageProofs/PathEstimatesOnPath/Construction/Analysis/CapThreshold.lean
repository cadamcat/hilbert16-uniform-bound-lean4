import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Filter

/- Proof sketch. As `eventually_cap_threshold` (CxCapped.lean): take `t₀` from
`eventually_poly_le_exp (64 * |W| * (1 + |C|) * 2 ^ (P + 1)) (P + 1)` and `T₀ = max (4/3 t₀) 1`;
for `f ≥ T₀`, `1 + C f plog P f ≤ (1 + |C|) (1 + f)^(P+1)` (`mul_plog_le`, `1 ≤ (1+f)^(P+1)`) and
`(1 + f)^(P+1) ≤ 2^(P+1) (1 + 3/4 f)^(P+1)`. -/
/-- The threshold making the child's rate and the width negligible against the cap value. -/
theorem eventually_cap_threshold_sector (W C : ℝ) (P : ℕ) :
    ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 64 * W * (1 + C * f * plog P f) ≤ Real.exp (3 / 4 * f) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
    (eventually_poly_le_exp (64 * |W| * (1 + |C|) * 2 ^ (P + 1)) (P + 1))
  refine ⟨max (4 / 3 * t₀) 1, fun f hf => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have ht : t₀ ≤ 3 / 4 * f := by
    have := le_max_left (4 / 3 * t₀) 1
    linarith
  have h := ht₀ (3 / 4 * f) ht
  have h1 := mul_plog_le hf1 P
  have h2 : (1 + f) ^ (P + 1) ≤ 2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpl := plog_nonneg hf1 P
  have habs : |1 + C * f * plog P f| ≤ 1 + |C| * (f * plog P f) := by
    calc
      |1 + C * f * plog P f| ≤ |1| + |C * f * plog P f| := abs_add_le _ _
      _ = 1 + |C| * (f * plog P f) := by
        rw [abs_one, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ f),
          abs_of_nonneg hpl]
        ring
  have hbase :
      64 * W * (1 + C * f * plog P f) ≤
        64 * |W| * (1 + |C| * (f * plog P f)) := by
    calc
      64 * W * (1 + C * f * plog P f) = 64 * (W * (1 + C * f * plog P f)) := by ring
      _ ≤ 64 * |W * (1 + C * f * plog P f)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ = 64 * |W| * |1 + C * f * plog P f| := by rw [abs_mul]; ring
      _ ≤ 64 * |W| * (1 + |C| * (f * plog P f)) := by
        have := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 64 * |W|)
        nlinarith
  have hone : 1 ≤ (1 + f) ^ (P + 1) :=
    one_le_pow₀ (by linarith : 1 ≤ 1 + f)
  have hpoly :
      1 + |C| * (f * plog P f) ≤ (1 + |C|) * (1 + f) ^ (P + 1) := by
    calc
      1 + |C| * (f * plog P f) ≤ (1 + f) ^ (P + 1) + |C| * (1 + f) ^ (P + 1) := by
        exact add_le_add hone (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
      _ = (1 + |C|) * (1 + f) ^ (P + 1) := by ring
  calc
    64 * W * (1 + C * f * plog P f) ≤
        64 * |W| * (1 + |C| * (f * plog P f)) := hbase
    _ ≤ 64 * |W| * ((1 + |C|) * (1 + f) ^ (P + 1)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (64 * |W| * (1 + |C|)) * (1 + f) ^ (P + 1) := by ring
    _ ≤ (64 * |W| * (1 + |C|)) *
        (2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (64 * |W| * (1 + |C|) * 2 ^ (P + 1)) *
        (1 + 3 / 4 * f) ^ (P + 1) := by ring
    _ ≤ Real.exp (3 / 4 * f) := h

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
