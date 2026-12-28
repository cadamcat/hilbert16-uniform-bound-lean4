import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma mixed_rat_lattice_gap {D : ℕ} (hD : 0 < D) {x y : ℚ}
    (hx : ∃ z : ℤ, x = (z : ℚ) / (D : ℚ))
    (hy : ∃ z : ℤ, y = (z : ℚ) / (D : ℚ)) (hne : x ≠ y) :
    1 / (D : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
  obtain ⟨zx, hx⟩ := hx
  obtain ⟨zy, hy⟩ := hy
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hzn : (zx : ℚ) ≠ (zy : ℚ) := by
    intro hz
    apply hne
    rw [hx, hy, hz]
  have hdiff : zx - zy ≠ 0 := by
    intro hz
    apply hzn
    exact_mod_cast (sub_eq_zero.mp hz)
  have hInt : (1 : ℤ) ≤ |zx - zy| := by
    have hp : 0 < |zx - zy| := abs_pos.mpr hdiff
    omega
  have hIntR : (1 : ℝ) ≤ |((zx - zy : ℤ) : ℝ)| := by
    exact_mod_cast hInt
  have hcast : ((zx - zy : ℤ) : ℝ) = (zx : ℝ) - (zy : ℝ) := by
    push_cast
    rfl
  have hxR : (x : ℝ) = (zx : ℝ) / (D : ℝ) := by
    exact_mod_cast hx
  have hyR : (y : ℝ) = (zy : ℝ) / (D : ℝ) := by
    exact_mod_cast hy
  rw [hcast] at hIntR
  rw [hxR, hyR, ← sub_div, abs_div, abs_of_pos hDr]
  exact div_le_div_of_nonneg_right hIntR (le_of_lt hDr)

/-- Source: `08-mixed.tex:349–358,536–553`.

Subtract the integer numerators supplied by hgrid. A nonzero integer difference has absolute value at least one; divide by the common positive denominator and cast Q to R. The two coordinates have the identical argument. Constants: common lattice unit 1/D with D a positive natural number, division in Q/R. -/
theorem mixedSmall_cost_lattice_gap (S : MixedSpec) (hD : 0 < mixedRateDenominator S)
    (hgrid : ∀ (T : OrderedMixedTree S) g,
      (∃ z : ℤ, (T.cost g).1 = (z : ℚ) / (mixedRateDenominator S : ℚ)) ∧
      (∃ z : ℤ, (T.cost g).2 = (z : ℚ) / (mixedRateDenominator S : ℚ))) :
    (∀ (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)), (T.cost g).1 ≠ (T.cost g').1 →
      1 / (mixedRateDenominator S : ℝ) ≤ |((T.cost g).1 : ℝ) - ((T.cost g').1 : ℝ)|) ∧
    (∀ (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)), (T.cost g).2 ≠ (T.cost g').2 →
      1 / (mixedRateDenominator S : ℝ) ≤ |((T.cost g).2 : ℝ) - ((T.cost g').2 : ℝ)|) := by
  constructor
  · intro T g g' hne
    exact mixed_rat_lattice_gap hD (hgrid T g).1 (hgrid T g').1 hne
  · intro T g g' hne
    exact mixed_rat_lattice_gap hD (hgrid T g).2 (hgrid T g').2 hne

end Hilbert16.MixedLayers
