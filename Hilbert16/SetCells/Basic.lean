import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.SetCellRefinement
/-!
# Dimension-indexed analytic decomposition of definable sets

The set decomposition is proved one dimension at a time. In dimension zero
the whole space is a point. In every dimension the whole space is one
analytic cell, so a family with no members has a one-cell partition.
-/

namespace Hilbert16.SetCells

open Hilbert16.Preparation Set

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

end Hilbert16.SetCells
