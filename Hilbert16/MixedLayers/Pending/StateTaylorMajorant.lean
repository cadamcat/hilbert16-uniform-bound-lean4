import Mathlib.Analysis.SpecificLimits.Normed
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`.

Rewrite the weighted majorant as M*(r/B)^m using B nonzero. The ratio lies in[0,1). Use summable_geometric_of_lt_one and tsum_geometric_of_lt_one, then factor the scalar M. Nonnegativity follows from M>=0 and B>0. This is a real geometric series, so no ENNReal conversion is needed.
Constants: exact normal mass M/(1-r/B); permits M=0 and r=0. -/
theorem stateTaylorMajorant_spec (M B r : ℝ) (hM : 0 ≤ M)
    (hB : 0 < B) (hr : 0 ≤ r) (hrB : r < B) :
    (∀ m : ℕ, 0 ≤ M / B ^ m) ∧
      Summable (fun m : ℕ => (M / B ^ m) * r ^ m) ∧
      (∑' m : ℕ, (M / B ^ m) * r ^ m) = M / (1 - r / B) := by
  have hratio_nonneg : 0 ≤ r / B := div_nonneg hr hB.le
  have hratio_lt_one : r / B < 1 := (div_lt_one hB).2 hrB
  have hterm (m : ℕ) : (M / B ^ m) * r ^ m = M * (r / B) ^ m := by
    rw [div_pow]
    ring
  have hgeom : Summable (fun m : ℕ => (r / B) ^ m) :=
    summable_geometric_of_lt_one hratio_nonneg hratio_lt_one
  refine ⟨fun m => div_nonneg hM (pow_nonneg hB.le m), ?_, ?_⟩
  · simpa only [hterm] using hgeom.mul_left M
  · calc
      (∑' m : ℕ, (M / B ^ m) * r ^ m) = M * ∑' m : ℕ, (r / B) ^ m := by
        rw [← tsum_mul_left]
        exact tsum_congr hterm
      _ = M * (1 - r / B)⁻¹ := by
        rw [tsum_geometric_of_lt_one hratio_nonneg hratio_lt_one]
      _ = M / (1 - r / B) := by simp only [div_eq_mul_inv]

end Hilbert16.MixedLayers
