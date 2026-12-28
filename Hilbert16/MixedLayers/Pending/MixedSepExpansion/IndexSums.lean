import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeConvergence
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeNumbering
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Separating the free term and fixing the charge index -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem tsum_option_of_summable {I : Type*} (f : Option I → ℂ)
    (hf : Summable (fun i : I => f (some i))) :
    (∑' i : Option I, f i) = f none + ∑' i : I, f (some i) := by
  classical
  let g : Option I → ℂ := fun i => match i with | none => 0 | some i => f (some i)
  have hginj : Function.Injective (@Option.some I) := fun _ _ h => Option.some.inj h
  have hg : HasSum g (∑' i : I, f (some i)) := by
    apply (hginj.hasSum_iff ?_).mp
    · simpa only [Function.comp_def, g] using hf.hasSum
    · intro i hi
      cases i with
      | none => rfl
      | some i => exact False.elim (hi ⟨i, rfl⟩)
  have hh : HasSum (fun i : Option I => if i = none then f none else 0) (f none) :=
    hasSum_ite_eq none (f none)
  apply HasSum.tsum_eq
  apply (hh.add hg).congr_fun
  intro i
  cases i <;> simp [g]

theorem chargeFunction_eq_residue_sum {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀) (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hL : q.1.1 ≠ 0) (hH : q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0)
    (hs : Summable (fun p : ℚ × ℕ × ℤ =>
      ‖residueIndexTerm c₀ (ν : ℝ) q.2 q.1.1 (q.1.2 - (c₀ : ℂ) * q.1.1) p‖)) :
    mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ (ν : ℝ) q =
      (if (if S.damped then c₀ else 0) = (ν : ℝ) then mixedFreeOutput S q.1.2 q.2 else 0) +
        ∑' p : ℚ × ℕ × ℤ, residueIndexTerm c₀ (ν : ℝ) q.2 q.1.1
          (q.1.2 - (c₀ : ℂ) * q.1.1) p := by
  classical
  let f : mixedTreeChargeSet S c₀ × ℚ × ℕ × ℤ → ℂ := fun i =>
    indexChargeTerm c₀ (ν : ℝ) q (some i)
  let g : ℚ × ℕ × ℤ → mixedTreeChargeSet S c₀ × ℚ × ℕ × ℤ := fun p => (ν, p)
  have hg : Function.Injective g := by intro p p' h; exact (Prod.mk.inj h).2
  have hzero : ∀ i ∉ Set.range g, f i = 0 := by
    rintro ⟨μ, B, l, e⟩ hi
    dsimp [f]
    rw [indexChargeTerm_some c₀ (ν : ℝ) q μ B l e hL hH]
    apply if_neg
    intro h
    apply hi
    refine ⟨(B, l, e), ?_⟩
    have hμ : μ = ν := Subtype.ext h
    simp only [g, hμ]
  have hterm (p : ℚ × ℕ × ℤ) : f (g p) =
      residueIndexTerm c₀ (ν : ℝ) q.2 q.1.1 (q.1.2 - (c₀ : ℂ) * q.1.1) p := by
    rcases p with ⟨B, l, e⟩
    dsimp [f, g]
    rw [indexChargeTerm_some c₀ (ν : ℝ) q ν B l e hL hH, if_pos rfl]
    rfl
  have hf : Summable f := (hg.summable_iff hzero).mp
    (hs.of_norm.congr (fun p => (hterm p).symm))
  have heq : (∑' i, f i) = ∑' p : ℚ × ℕ × ℤ,
      residueIndexTerm c₀ (ν : ℝ) q.2 q.1.1 (q.1.2 - (c₀ : ℂ) * q.1.1) p := by
    apply (hg.tsum_eq ?_).symm.trans (tsum_congr hterm)
    intro i hi
    by_contra h
    exact hi (hzero i h)
  rw [chargeFunction_eq_index_tsum, tsum_option_of_summable _ hf, indexChargeTerm_none]
  exact congrArg (fun z => _ + z) heq

theorem chargeFunction_of_not_tree {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hL : q.1.1 ≠ 0) (hH : q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0)
    (hν : ν ∉ mixedTreeChargeSet S c₀) :
    mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q =
      if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S q.1.2 q.2 else 0 := by
  classical
  have hz (i : mixedTreeChargeSet S c₀ × ℚ × ℕ × ℤ) :
      indexChargeTerm c₀ ν q (some i) = 0 := by
    rcases i with ⟨μ, B, l, e⟩
    rw [indexChargeTerm_some c₀ ν q μ B l e hL hH, if_neg ?_]
    intro h
    exact hν (h ▸ μ.property)
  rw [chargeFunction_eq_index_tsum,
    tsum_option_of_summable _ (summable_zero.congr (fun i => (hz i).symm)), indexChargeTerm_none]
  simp only [hz, tsum_zero, add_zero]

end Hilbert16.MixedLayers.MixedSepExpansion
