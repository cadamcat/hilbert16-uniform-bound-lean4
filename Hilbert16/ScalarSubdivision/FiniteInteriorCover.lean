import Mathlib.Topology.Baire.Lemmas
/-! # Interiors and actual frontiers of finite closed covers -/

namespace Hilbert16.ScalarSubdivision

open Set

universe u v

theorem finite_closed_cover_dense_interiors {X : Type u} {ι : Type v}
    [TopologicalSpace X] [Finite ι] (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) (hcover : ∀ x, ∃ i, x ∈ F i) :
    Dense (⋃ i, interior (F i)) := by
  have hd : Dense (⋂ i, (frontier (F i))ᶜ) := by
    rw [← sInter_range]
    apply (finite_range (fun i => (frontier (F i))ᶜ)).dense_sInter
    · rintro _ ⟨i, rfl⟩
      exact isClosed_frontier.isOpen_compl
    · rintro _ ⟨i, rfl⟩
      exact interior_eq_empty_iff_dense_compl.mp (interior_frontier (hF i))
  apply hd.mono
  intro x hx
  obtain ⟨i, hi⟩ := hcover x
  refine mem_iUnion.mpr ⟨i, ?_⟩
  by_contra hnot
  exact (mem_iInter.mp hx i) (by rw [(hF i).frontier_eq]; exact ⟨hi, hnot⟩)

/-- Relative closedness suffices: every point of the open covered set lies
in the closure of an actual interior piece. -/
theorem finite_relative_closed_cover_interiors {X : Type u} {ι : Type v}
    [TopologicalSpace X] [Finite ι] [Nonempty ι] {U : Set X} (hU : IsOpen U)
    (R : ι → Set X) (hR : ∀ i, IsOpen (U \ R i))
    (hcover : ∀ x ∈ U, ∃ i, x ∈ R i) {x : X} (hx : x ∈ U) :
    ∃ i, x ∈ closure (interior (R i)) := by
  classical
  let H (i : ι) : Set X := (U \ R i)ᶜ
  have hH : ∀ i, IsClosed (H i) := fun i => (hR i).isClosed_compl
  have hHcover (y : X) : ∃ i, y ∈ H i := by
    by_cases hy : y ∈ U
    · obtain ⟨i, hi⟩ := hcover y hy
      exact ⟨i, fun h => h.2 hi⟩
    · exact ⟨Classical.arbitrary ι, fun h => hy h.1⟩
  have hd := finite_closed_cover_dense_interiors H hH hHcover
  have hsub : U ∩ (⋃ i, interior (H i)) ⊆ ⋃ i, interior (R i) := by
    rintro y ⟨hy, hint⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hint
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hlocal : U ∩ interior (H i) ⊆ R i := by
      rintro z ⟨hz, hzi⟩
      by_contra hn
      exact (interior_subset hzi) ⟨hz, hn⟩
    exact interior_maximal hlocal (hU.inter isOpen_interior) ⟨hy, hi⟩
  have hclosure := closure_mono hsub (hd.open_subset_closure_inter hU hx)
  rw [closure_iUnion_of_finite] at hclosure
  exact mem_iUnion.mp hclosure

theorem finite_relative_closed_cover_frontiers {X : Type u} {ι : Type v}
    [TopologicalSpace X] [Finite ι] [Nonempty ι] {U : Set X} (hU : IsOpen U)
    (R : ι → Set X) (hR : ∀ i, IsOpen (U \ R i))
    (hcover : ∀ x ∈ U, ∃ i, x ∈ R i) {x : X} (hx : x ∈ U) :
    ∃ i, x ∈ interior (R i) ∨ x ∈ frontier (interior (R i)) := by
  obtain ⟨i, hi⟩ := finite_relative_closed_cover_interiors hU R hR hcover hx
  exact ⟨i, by simpa only [closure_eq_self_union_frontier, mem_union] using hi⟩

#print axioms finite_relative_closed_cover_frontiers

end Hilbert16.ScalarSubdivision
