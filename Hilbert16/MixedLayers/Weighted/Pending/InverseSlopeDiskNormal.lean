import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.Pending.InverseSlopeNormalCriterion
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A polynomial in the degree is dominated by a geometric sequence with ratio `3/2`. -/
private theorem poly_le_three_halves_pow (p : ℕ) :
    ∃ K : ℝ, ∀ d : ℕ, ((d : ℝ) + 1) ^ p ≤ K * (3 / 2 : ℝ) ^ d := by
  -- `n ^ p / (3/2) ^ n` tends to zero, hence is bounded above.
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ p / (3 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num)
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  refine ⟨M * (3 / 2 : ℝ), fun d => ?_⟩
  -- Apply the bound at the index `d + 1`, which is the shift from `d` to `d + 1`.
  have h1 : ((d + 1 : ℕ) : ℝ) ^ p / (3 / 2 : ℝ) ^ (d + 1) ≤ M :=
    hM (Set.mem_range_self (d + 1))
  have h2 : ((d + 1 : ℕ) : ℝ) ^ p ≤ M * (3 / 2 : ℝ) ^ (d + 1) :=
    (div_le_iff₀ (by positivity)).1 h1
  push_cast at h2
  calc ((d : ℝ) + 1) ^ p ≤ M * (3 / 2 : ℝ) ^ (d + 1) := h2
    _ = M * (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ d := by ring

/-- Disk data with a nonnegative fast radius give inverse-slope normality.
Source: `08-mixed.tex:1084–1118,1130–1135`. -/
theorem InverseSlopeDisk.normal {S : MixedSpec} {ι : Type} {d : ι → ℕ} {c rE rv reta : ℝ} {A : ι → ℝ}
    {f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ} (hc : 0 < c) (hE : 0 ≤ rE)
    (hD : InverseSlopeDisk S d c rE rv reta A f) : InverseSlopeNormal S d rE rv reta f := by
  obtain ⟨hA, hsum0, hgerm, hbound⟩ := hD
  refine InverseSlopeNormal.of_disk_bounds S d hc f A hA hgerm hbound ?_
  intro p
  obtain ⟨K, hK⟩ := poly_le_three_halves_pow p
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hsum0.mul_left K)
  · exact mul_nonneg (mul_nonneg (hA i) (by positivity)) (pow_nonneg hE _)
  · calc A i * ((d i : ℝ) + 1) ^ p * rE ^ d i
        ≤ A i * (K * (3 / 2 : ℝ) ^ d i) * rE ^ d i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK (d i)) (hA i)) (pow_nonneg hE _)
      _ = K * (A i * (3 / 2 * rE) ^ d i) := by rw [mul_pow]; ring

end Hilbert16.MixedLayers
