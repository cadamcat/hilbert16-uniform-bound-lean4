import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryResidueNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Monomials
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalConstructors
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFinite
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeNumbering
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Reindexing the auxiliary seed by the actual separated numbering -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def auxiliarySeedTreeTerm (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ ν : ℝ)
    (p : ℕ) (q : AuxiliaryPoint S) : ℂ := by
  classical
  exact if p = mixedSeparatedNumbering S c₀ none then 0 else
    auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν p q

def auxiliarySeedFreeTerm (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ ν : ℝ)
    (p : ℕ) (q : AuxiliaryPoint S) : ℂ := by
  classical
  exact if p = mixedSeparatedNumbering S c₀ none then
    auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν p q else 0

theorem auxiliarySeed_split (S : MixedSpec) [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (p : ℕ) (q : AuxiliaryPoint S) :
    auxiliarySeedTreeTerm S c₀ ν p q + auxiliarySeedFreeTerm S c₀ ν p q =
      auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν p q := by
  classical
  by_cases h : p = mixedSeparatedNumbering S c₀ none <;>
    simp only [auxiliarySeedTreeTerm, auxiliarySeedFreeTerm, h, ↓reduceIte, zero_add, add_zero]

theorem auxiliaryChargeTerm_at_some {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (μ : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) (q : AuxiliaryPoint S) :
    auxiliaryChargeTerm (mixedSeparatedComplexRecipe S c₀) c₀ ν
      (mixedSeparatedNumbering S c₀ (some (μ, B, l, e))) q =
        if (μ : ℝ) = ν then auxiliaryResidueTerm c₀ μ (B, l, e) q else 0 := by
  classical
  unfold auxiliaryChargeTerm
  rw [monomial_at_number, coefficient_at_number, (separated_monomial_charge c₀ μ B l e).1]
  rfl

def auxiliaryResidueNumbering (S : MixedSpec) [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀) (p : ℚ × ℕ × ℤ) : ℕ :=
  mixedSeparatedNumbering S c₀ (some (ν, p.1, p.2.1, p.2.2))

theorem auxiliaryResidueNumbering_injective (S : MixedSpec) [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀) : Function.Injective (auxiliaryResidueNumbering S c₀ ν) := by
  intro p p' h
  have hh := numbering_injective S c₀ h
  have ht := congrArg (Option.map Prod.snd) hh
  simpa only [Option.map_some, Option.some.injEq, Prod.mk.eta] using ht

theorem auxiliarySeedTreeTerm_at_residue {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀) (p : ℚ × ℕ × ℤ) (q : AuxiliaryPoint S) :
    auxiliarySeedTreeTerm S c₀ ν (auxiliaryResidueNumbering S c₀ ν p) q =
      auxiliaryResidueTerm c₀ ν p q := by
  classical
  have hn : auxiliaryResidueNumbering S c₀ ν p ≠ mixedSeparatedNumbering S c₀ none := by
    intro h
    have hh := numbering_injective S c₀ h
    cases hh
  rw [auxiliarySeedTreeTerm, if_neg hn]
  rw [auxiliaryResidueNumbering, auxiliaryChargeTerm_at_some, if_pos rfl]

theorem auxiliarySeedTreeTerm_off_residue {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀) (p : ℕ)
    (hp : p ∉ range (auxiliaryResidueNumbering S c₀ ν)) (q : AuxiliaryPoint S) :
    auxiliarySeedTreeTerm S c₀ ν p q = 0 := by
  classical
  by_cases hn : p = mixedSeparatedNumbering S c₀ none
  · simp only [auxiliarySeedTreeTerm, hn, if_true]
  rw [auxiliarySeedTreeTerm, if_neg hn]
  by_cases hnum : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · obtain ⟨i, rfl⟩ := hnum
    cases i with
    | none => exact (hn rfl).elim
    | some i =>
      rcases i with ⟨μ, B, l, e⟩
      rw [auxiliaryChargeTerm_at_some]
      apply if_neg
      intro hμ
      have hm : μ = ν := Subtype.ext hμ
      subst μ
      exact hp ⟨(B, l, e), rfl⟩
  · unfold auxiliaryChargeTerm
    rw [coefficient_off_range c₀ p hnum]
    split_ifs <;> simp only [zero_mul]

theorem auxiliarySeedTreeTerm_normal {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀) (U : Set (AuxiliaryPoint S))
    (hf : NormallySummableOn (auxiliaryResidueTerm c₀ ν) U) :
    NormallySummableOn (auxiliarySeedTreeTerm S c₀ ν) U :=
  normallySummableOn_reindex hf (auxiliaryResidueNumbering S c₀ ν)
    (auxiliaryResidueNumbering_injective S c₀ ν)
    (auxiliarySeedTreeTerm_at_residue c₀ ν) (auxiliarySeedTreeTerm_off_residue c₀ ν)

theorem auxiliarySeedTreeTerm_zero_of_not_mem {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (hν : ν ∉ mixedTreeChargeSet S c₀) (p : ℕ) (q : AuxiliaryPoint S) :
    auxiliarySeedTreeTerm S c₀ ν p q = 0 := by
  classical
  by_cases hn : p = mixedSeparatedNumbering S c₀ none
  · simp only [auxiliarySeedTreeTerm, hn, if_true]
  rw [auxiliarySeedTreeTerm, if_neg hn]
  by_cases hnum : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · obtain ⟨i, rfl⟩ := hnum
    cases i with
    | none => exact (hn rfl).elim
    | some i =>
      rcases i with ⟨μ, B, l, e⟩
      rw [auxiliaryChargeTerm_at_some]
      apply if_neg
      intro h
      exact hν (h ▸ μ.property)
  · unfold auxiliaryChargeTerm
    rw [coefficient_off_range c₀ p hnum]
    split_ifs <;> simp only [zero_mul]

end Hilbert16.MixedLayers.MixedSepExpansion
