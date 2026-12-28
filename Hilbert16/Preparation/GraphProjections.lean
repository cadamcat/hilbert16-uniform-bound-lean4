import Hilbert16.Preparation.CellBases
import Hilbert16.Preparation.GraphProjectionStatement
import Hilbert16.Preparation.Statements
/-!
# Projection of analytic graph partitions

A single-valued graph identifies each cell's last-coordinate fiber with
its parameter, so the partition projects without changing its cell count.
-/

namespace Hilbert16.Preparation

open Set

/-- Project an analytic cell partition of a single-valued graph to its parameter base. -/
theorem graph_partition_projection_proof : GraphPartitionProjection := by
  intro n S D f hgraph
  have hlast (i : Fin D.count) (z : Space (n + 1)) (hz : z ∈ D.cell i) :
      z (Fin.last n) = f (Fin.init z) :=
    hgraph z ((D.cover z).mpr ⟨i, hz⟩)
  have himage (m : ℕ) (hm : m ≤ n) (C : Set (Space (n + 1))) :
      initialCoordinates m hm '' parameterBase C =
        initialCoordinates m (hm.trans (Nat.le_succ n)) '' C := by
    ext q
    constructor
    · rintro ⟨p, ⟨u, hu⟩, rfl⟩
      refine ⟨Fin.snoc p u, hu, ?_⟩
      ext j
      exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℝ) u p
        ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Fin.init z, ⟨z (Fin.last n), ?_⟩, ?_⟩
      · simpa only [Fin.snoc_init_self] using hz
      · ext j
        rfl
  let E : AnalyticCellPartition (parameterBase S) :=
    { count := D.count
      cell := fun i => parameterBase (D.cell i)
      analyticCell := fun i => (D.analyticCell i).parameterBase
      definableCell := fun i => GloballySubanalytic.projection (D.definableCell i)
      cover := by
        intro p
        constructor
        · rintro ⟨u, hu⟩
          obtain ⟨i, hi⟩ := (D.cover (Fin.snoc p u)).mp hu
          exact ⟨i, u, hi⟩
        · rintro ⟨i, u, hu⟩
          exact ⟨u, (D.cover (Fin.snoc p u)).mpr ⟨i, hu⟩⟩
      disjoint := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro p hpi hpj
        obtain ⟨u, hu⟩ := hpi
        obtain ⟨v, hv⟩ := hpj
        have huf : u = f p := by
          simpa only [Fin.snoc_last, Fin.init_snoc] using
            hlast i (Fin.snoc p u) hu
        have hvf : v = f p := by
          simpa only [Fin.snoc_last, Fin.init_snoc] using
            hlast j (Fin.snoc p v) hv
        subst u
        subst v
        exact (D.disjoint i j hij).notMem_of_mem_left hu hv
      cylindrical := by
        intro m hm i j
        simpa only [himage m hm] using
          D.cylindrical m (hm.trans (Nat.le_succ n)) i j }
  refine ⟨E, rfl, ?_⟩
  intro i
  exact ⟨i, rfl⟩

#print axioms graph_partition_projection_proof

end Hilbert16.Preparation
