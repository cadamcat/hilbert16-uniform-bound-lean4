import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.Weighted.SmallPresentation
/-!
# The small-damping charges lie on the lattice `ℕ / q`
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/-- The main cost at slope zero of an ordered tree is a nonnegative integer multiple of `1 / q`,
where `q` is the common denominator of the rate lists. -/
private lemma mainCost_zero_eq_nat_div (hcost : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ k : ℕ, mixedMainCost T.cost 0 g = (k : ℝ) / (mixedRateDenominator S : ℝ) := by
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast hcost.denominator_positive
  obtain ⟨z, hz⟩ := (hcost.lattice T g).1
  have hmain : mixedMainCost T.cost 0 g = ((T.cost g).1 : ℝ) := by
    simp [mixedMainCost]
  have hR : ((T.cost g).1 : ℝ) = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hz]
    simp
  have hnn : 0 ≤ mixedMainCost T.cost 0 g := hcost.main_nonnegative T g
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
    have hmul := mul_nonneg hnn hq.le
    rw [hmain, hR, div_mul_cancel₀ _ hq.ne'] at hmul
    exact hmul
  have hz_int : 0 ≤ z := by exact_mod_cast hz0
  have hz_nat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hz_int)
  refine ⟨z.toNat, ?_⟩
  rw [hmain, hR, ← hz_nat]

/- Proof sketch. `smallChargeSet S = insert 0 (mixedTreeChargeSet S 0)`: `0 = 0 / q`. A tree charge is
`mixedMainCost T.cost 0 j = (T.cost j).1` (`zero_mul`, `add_zero`; `mixedMainCharges` is the image of
`mixedMainCost`, `Finset.mem_image`) and `hcost.lattice T j` writes `(T.cost j).1 = z / q` with `z : ℤ`;
`hcost.main_nonnegative` gives `0 ≤ z / q`, hence `0 ≤ z` (`q > 0` by `hcost.denominator_positive`), so
`z = z.toNat` (`Int.toNat_of_nonneg`); cast `ℚ → ℝ` (`Rat.cast_div`, `Rat.cast_intCast`, `Rat.cast_natCast`).
Finiteness: the set is contained in the image of `Finset.range (⌈q N⌉₊ + 1)` under `k ↦ k / q` (`k / q < N` gives
`k < q N ≤ ⌈q N⌉₊`), `Set.Finite.subset (Finset.finite_toSet _)`. -/
/-- Every small-damping charge is `k / q` with `k : ℕ`, and the charges below any `N` form a finite set. -/
theorem smallChargeSet_lattice (hcost : MixedSmallCostControl S) :
    (∀ ν ∈ smallChargeSet S, ∃ k : ℕ, ν = (k : ℝ) / (mixedRateDenominator S : ℝ)) ∧
      ∀ N : ℝ, {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}.Finite := by
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast hcost.denominator_positive
  have hcharge : ∀ ν ∈ smallChargeSet S,
      ∃ k : ℕ, ν = (k : ℝ) / (mixedRateDenominator S : ℝ) := by
    intro ν hν
    rcases Set.mem_insert_iff.mp hν with hzero | htree
    · subst hzero
      exact ⟨0, by simp⟩
    · rcases htree with ⟨T, hT⟩
      have hmain : ∃ j : Fin (T.eventCount + 1), mixedMainCost T.cost 0 j = ν := by
        simpa [mixedMainCharges] using hT
      obtain ⟨j, rfl⟩ := hmain
      exact mainCost_zero_eq_nat_div hcost T j
  refine ⟨hcharge, fun N => ?_⟩
  refine (Finset.finite_toSet ((Finset.range (⌈(mixedRateDenominator S : ℝ) * N⌉₊ + 1)).image
    (fun k : ℕ => (k : ℝ) / (mixedRateDenominator S : ℝ)))).subset ?_
  rintro ν ⟨hν, hνN⟩
  obtain ⟨k, rfl⟩ := hcharge ν hν
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
  have hk : (k : ℝ) < (mixedRateDenominator S : ℝ) * N := by
    rw [mul_comm]
    exact (div_lt_iff₀ hq).mp hνN
  have hk' : (k : ℝ) ≤ (⌈(mixedRateDenominator S : ℝ) * N⌉₊ : ℝ) :=
    hk.le.trans (Nat.le_ceil _)
  have hk'' : k ≤ ⌈(mixedRateDenominator S : ℝ) * N⌉₊ := by exact_mod_cast hk'
  omega

end Hilbert16.MixedLayers
