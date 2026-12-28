import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAggregate
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.TreeCountable
/-! # Identifying the charge sum with the comparable recipe -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def treeIndexTerm {S : MixedSpec} (c₀ ν : ℝ)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) : MixedComparableIndex S c₀ → ℂ
  | none => 0
  | some i => baseIndexTerm c₀ ν x (some i)

/-- The distinguished index is the free solution, assigned to its main charge. -/
theorem base_free_term {S : MixedSpec} (c₀ ν : ℝ)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) :
    baseIndexTerm c₀ ν x none =
      if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S x.1.2 x.2 else 0 := by
  classical
  cases hd : S.damped with
  | false =>
    by_cases h : 0 = ν
    · subst ν; simp [baseIndexTerm, mixedFreeOutput, hd]
    · simp [baseIndexTerm, hd, h]
  | true =>
    by_cases h : c₀ = ν
    · subst ν
      simp only [baseIndexTerm, hd, ↓reduceIte,
        Complex.ofReal_one, neg_one_mul, mixedFreeOutput]
      rw [mul_assoc, ← Complex.exp_add]
      have he : -(x.1.2 - (c₀ : ℂ) * x.1.1) + -(c₀ : ℂ) * x.1.1 = -x.1.2 := by ring
      rw [he, mul_comm]
    · simp [baseIndexTerm, hd, h]

/-- An absolutely convergent cluster series supplies the corresponding recipe charge. -/
theorem base_charge_eq_of_hasSum {S : MixedSpec} (c₀ ν : ℝ)
    (hν : ν ∈ mixedTreeChargeSet S c₀)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) {Z : ℂ}
    (hsum : HasSum (fun aq : ℕ × ℕ =>
      mixedTreeClusterSum c₀ ν aq.1 aq.2 x.2 (x.1.2 - (c₀ : ℂ) * x.1.1) *
        Complex.exp (-(ν : ℂ) * x.1.1) * x.1.1 ^ aq.1 * (x.1.1⁻¹) ^ aq.2) Z) :
    mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν x =
      (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S x.1.2 x.2 else 0) + Z := by
  classical
  let embed : ℕ × ℕ → MixedComparableIndex S c₀ := fun aq => some (⟨ν, hν⟩, aq)
  have hinj : Function.Injective embed := by
    intro p q he
    simpa only [embed, Option.some.injEq, Prod.mk.injEq, true_and] using he
  have hzero : ∀ i ∉ Set.range embed, treeIndexTerm c₀ ν x i = 0 := by
    intro i hi
    cases i with
    | none => rfl
    | some i =>
      rcases i with ⟨χ, a, q⟩
      have hne : (χ : ℝ) ≠ ν := by
        intro he
        have hχ : χ = ⟨ν, hν⟩ := Subtype.ext he
        subst χ
        exact hi ⟨(a, q), rfl⟩
      simp [treeIndexTerm, baseIndexTerm, hne]
  have ht : HasSum (treeIndexTerm c₀ ν x) Z := by
    apply (hinj.hasSum_iff hzero).mp
    exact hsum.congr_fun (fun aq => by simp [treeIndexTerm, embed, baseIndexTerm])
  have hb : HasSum (baseIndexTerm c₀ ν x) (baseIndexTerm c₀ ν x none + Z) := by
    apply ((hasSum_ite_eq none (baseIndexTerm c₀ ν x none)).add ht).congr_fun
    intro i
    cases i <;> simp [treeIndexTerm]
  rw [base_charge_index_sum, hb.tsum_eq, base_free_term]

theorem base_charge_eq_of_not_mem {S : MixedSpec} (c₀ ν : ℝ)
    (hν : ν ∉ mixedTreeChargeSet S c₀) (x : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν x =
      if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S x.1.2 x.2 else 0 := by
  classical
  rw [base_charge_index_sum, tsum_eq_single none, base_free_term]
  intro i hi
  cases i with
  | none => exact (hi rfl).elim
  | some i =>
    rcases i with ⟨χ, a, q⟩
    have hne : (χ : ℝ) ≠ ν := fun he => hν (he ▸ χ.property)
    simp [baseIndexTerm, hne]

end Hilbert16.MixedLayers.MixedChargeExpansion
