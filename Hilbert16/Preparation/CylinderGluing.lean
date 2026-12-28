import Mathlib.Data.Fintype.BigOperators
import Hilbert16.Preparation.DefinablePartitionRefinement
import Hilbert16.Preparation.GraphPartitions
import Hilbert16.Preparation.Statements
/-!
# Combining analytic cylinder partitions over a base partition

Child partitions whose cells project onto their whole parent base cell
combine into one cylindrical analytic partition. The dependent indexing
equivalence retains the child cells and their attached data.
-/

namespace Hilbert16.Preparation

open Set

/-- Cylinder partitions with whole-base projections combine over a finite analytic base partition. -/
theorem exists_cylinder_partition_gluing {n : ℕ} {S : Set (Space n)}
    (D : AnalyticCellPartition S)
    (F : (i : Fin D.count) →
      AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ D.cell i})
    (hbase : ∀ i k,
      (fun z : Space (n + 1) => (Fin.init z : Space n)) '' (F i).cell k = D.cell i) :
    ∃ (G : AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ S})
      (e : Fin G.count ≃ (Σ i : Fin D.count, Fin (F i).count)),
      G.count = ∑ i : Fin D.count, (F i).count ∧
      ∀ k, G.cell k = (F (e k).1).cell (e k).2 := by
  classical
  obtain ⟨N, e, hdef, hcover, hdisjoint⟩ := exists_definable_partition_refinement
    {z : Space (n + 1) | Fin.init z ∈ S}
    (fun i : Fin D.count => {z : Space (n + 1) | Fin.init z ∈ D.cell i})
    (fun i => (F i).count) (fun i k => (F i).cell k)
    (fun z => D.cover (Fin.init z))
    (by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      exact Set.disjoint_left.mp (D.disjoint i j hij) hzi hzj)
    (fun i k => (F i).definableCell k)
    (fun i z => (F i).cover z)
    (fun i j k hjk => (F i).disjoint j k hjk)
  let G : AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ S} :=
    { count := N
      cell := fun k => (F (e k).1).cell (e k).2
      analyticCell := fun k => (F (e k).1).analyticCell (e k).2
      definableCell := hdef
      cover := hcover
      disjoint := hdisjoint
      cylindrical := by
        intro m hm k l
        by_cases hmn : m ≤ n
        · rw [initialCoordinates_image_of_init_image_eq (hbase _ _) hmn hm,
            initialCoordinates_image_of_init_image_eq (hbase _ _) hmn hm]
          exact D.cylindrical m hmn (e k).1 (e l).1
        · have heq : m = n + 1 :=
            le_antisymm hm (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))
          subst m
          have hid : (initialCoordinates (n + 1) hm :
              Space (n + 1) → Space (n + 1)) = id := by
            funext z a
            rfl
          simp only [hid, Set.image_id]
          by_cases hkl : k = l
          · exact Or.inl (congrArg (fun k => (F (e k).1).cell (e k).2) hkl)
          · exact Or.inr (hdisjoint k l hkl) }
  refine ⟨G, e, ?_, fun _ => rfl⟩
  change N = ∑ i : Fin D.count, (F i).count
  simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr e

end Hilbert16.Preparation
