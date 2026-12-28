import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
/-!
# Uniform bounds for a finite family of real powers near one

Continuity at one gives a common positive neighborhood on which every
power in a finite family lies between a prescribed reciprocal pair.
The exponents may be arbitrary real numbers.
-/

namespace Hilbert16.Preparation

open Filter Set Topology

/-- Finitely many real powers remain uniformly bounded near one. -/
theorem exists_uniform_rpow_bounds_near_one
    {N : ℕ} (q : Fin N → ℝ) {κ : ℝ} (hκ : 1 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ v : ℝ, |v - 1| ≤ ρ →
      0 < v ∧ ∀ j, κ⁻¹ ≤ Real.rpow v (q j) ∧ Real.rpow v (q j) ≤ κ := by
  have hrpow1 (r : ℝ) : Real.rpow 1 r = 1 := Real.one_rpow r
  have hpower (j : Fin N) :
      ∀ᶠ v : ℝ in 𝓝 (1 : ℝ),
        κ⁻¹ < Real.rpow v (q j) ∧ Real.rpow v (q j) < κ := by
    have hc : ContinuousAt (fun v : ℝ => Real.rpow v (q j)) 1 :=
      Real.continuousAt_rpow_const 1 (q j) (Or.inl one_ne_zero)
    have hmem : Ioo κ⁻¹ κ ∈ 𝓝 (Real.rpow 1 (q j)) := by
      rw [hrpow1]
      exact Ioo_mem_nhds (inv_lt_one_of_one_lt₀ hκ) hκ
    exact hc.tendsto hmem
  have hpos : ∀ᶠ v : ℝ in 𝓝 (1 : ℝ), 0 < v := Ioi_mem_nhds zero_lt_one
  have hall : ∀ᶠ v : ℝ in 𝓝 (1 : ℝ),
      0 < v ∧ ∀ j, κ⁻¹ < Real.rpow v (q j) ∧ Real.rpow v (q j) < κ :=
    hpos.and (Filter.eventually_all.mpr hpower)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
  intro v hv
  have hvδ : dist v 1 < δ := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (by linarith)
  obtain ⟨hvpos, hpowers⟩ := hball hvδ
  exact ⟨hvpos, fun j => ⟨(hpowers j).1.le, (hpowers j).2.le⟩⟩

end Hilbert16.Preparation
