import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.Statements
/-!
# Compatible analytic refinement in zero dimensions

The zero-dimensional real space has a single point. Its one-cell analytic
partition is compatible with every collection of subsets.
-/

namespace Hilbert16.Preparation

open Set

/-- Every finite family of subsets of zero-dimensional space has a compatible
analytic partition consisting of one cell. -/
theorem exists_zeroDimensional_compatible_partition {M : ℕ}
    (A : Fin M → Set (Space 0)) :
    ∃ D : AnalyticCellPartition (univ : Set (Space 0)),
      D.count = 1 ∧ ∀ k i, D.cell k ⊆ A i ∨ Disjoint (D.cell k) (A i) := by
  classical
  let D : AnalyticCellPartition (univ : Set (Space 0)) :=
    { count := 1
      cell := fun _ => univ
      analyticCell := fun _ => IsAnalyticCell.point
      definableCell := fun _ => IsAnalyticCell.point.globallySubanalytic
      cover := by intro x; simp
      disjoint := by
        intro i j hne
        exact False.elim (hne (Subsingleton.elim i j))
      cylindrical := fun _ _ _ _ => Or.inl rfl }
  refine ⟨D, rfl, ?_⟩
  intro k i
  by_cases hi : (0 : Space 0) ∈ A i
  · left
    intro x _
    have hx : x = (0 : Space 0) := Subsingleton.elim _ _
    simpa only [hx] using hi
  · right
    apply Set.disjoint_left.mpr
    intro x _ hxA
    apply hi
    have hx : x = (0 : Space 0) := Subsingleton.elim _ _
    simpa only [hx] using hxA

end Hilbert16.Preparation
