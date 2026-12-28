import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.ZeroDimensionalRefinement
/-!
# Dimension-indexed analytic decomposition of definable sets

The set decomposition is proved one dimension at a time. In dimension zero
the whole space is a point. In every dimension the whole space is one
analytic cell, so a family with no members has a one-cell partition.
-/

namespace Hilbert16.SetCells

open Hilbert16.Preparation Set

/-- Compatible analytic cylindrical decomposition in one fixed dimension. -/
def CompatibleAnalyticCellDecompositionAt (n : ℕ) : Prop :=
  ∀ (M : ℕ) (S : Fin M → Set (Space n)),
    (∀ i, GloballySubanalytic (S i)) →
      ∃ D : AnalyticCellPartition (univ : Set (Space n)),
        ∀ c i, D.cell c ⊆ S i ∨ Disjoint (D.cell c) (S i)

/-- Set decomposition in every dimension is the dimension-indexed family of statements. -/
theorem compatibleAnalyticCellDecomposition_iff_forall :
    CompatibleAnalyticCellDecomposition ↔
      ∀ n, CompatibleAnalyticCellDecompositionAt n := by
  constructor
  · intro h n M S hS
    exact h n M S hS
  · intro h n M S hS
    exact h n M S hS

/-- The zero-dimensional space has a compatible analytic partition for every family. -/
theorem compatibleAnalyticCellDecompositionAt_zero :
    CompatibleAnalyticCellDecompositionAt 0 := by
  intro M S _
  obtain ⟨D, _, hcompat⟩ := exists_zeroDimensional_compatible_partition S
  exact ⟨D, hcompat⟩

/-- The whole coordinate space is an analytic cylindrical cell. -/
theorem IsAnalyticCell.univ : ∀ n : ℕ, IsAnalyticCell (Set.univ : Set (Space n))
  | 0 => IsAnalyticCell.point
  | n + 1 => by
      have hcell := IsAnalyticCell.cylinder (IsAnalyticCell.univ n)
      convert hcell using 1
      ext z
      simp

/-- The one-cell partition of the whole coordinate space. -/
def trivialAnalyticPartition (n : ℕ) :
    AnalyticCellPartition (univ : Set (Space n)) where
  count := 1
  cell := fun _ => univ
  analyticCell := fun _ => IsAnalyticCell.univ n
  definableCell := fun _ => GloballySubanalytic.univ
  cover := by
    intro x
    refine ⟨?_, ?_⟩
    · intro _
      exact ⟨0, mem_univ x⟩
    · rintro ⟨_, _⟩
      exact mem_univ x
  disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim i j))
  cylindrical := by
    intro _ _ _ _
    exact Or.inl rfl

/-- A family with no sets admits the one-cell partition of the whole space. -/
theorem exists_empty_family_partition (n : ℕ) :
    ∃ D : AnalyticCellPartition (univ : Set (Space n)),
      ∀ (c : Fin D.count) (i : Fin 0),
        D.cell c ⊆ (fun j : Fin 0 => Fin.elim0 j : Fin 0 → Set (Space n)) i ∨
          Disjoint (D.cell c)
            ((fun j : Fin 0 => Fin.elim0 j : Fin 0 → Set (Space n)) i) := by
  refine ⟨trivialAnalyticPartition n, ?_⟩
  intro _ i
  exact Fin.elim0 i

end Hilbert16.SetCells
