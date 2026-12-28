import Mathlib.Data.Set.Finite.Lattice
import Hilbert16.Preparation.Cells
import Hilbert16.Preparation.Statements
/-!
# Isolated zeros in a finite analytic cell partition

A preconnected set of zeros containing an ambient isolated zero is a singleton.
There are therefore only finitely many ambient isolated zeros in a set covered
by finitely many analytic cylindrical cells.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology

/-- A finite analytic cell partition of a set of zeros contains finitely many ambient isolated zeros. -/
theorem AnalyticCellPartition.finite_isolatedZeros
    {n m : ℕ} {S : Set (Space n)} {F : Space n → Space m}
    (D : AnalyticCellPartition S) (hzero : ∀ x ∈ S, F x = 0) :
    {x | x ∈ S ∧ IsIsolatedZeroWithin F univ x}.Finite := by
  classical
  have hcellZero (i : Fin D.count) : ∀ z ∈ D.cell i, F z = 0 :=
    fun z hz => hzero z ((D.cover z).mpr ⟨i, hz⟩)
  have hcellSubsingleton (i : Fin D.count) :
      {x | x ∈ D.cell i ∧ IsIsolatedZeroWithin F univ x}.Subsingleton := by
    intro x hx y hy
    obtain ⟨_, _, U, hU, hiso⟩ := hx.2
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    by_contra hxy
    have hyV : y ∉ V := by
      intro hyV
      exact hxy (hiso y (hVU hyV) (mem_univ y) (hcellZero i y hy.1)).symm
    have hcover : D.cell i ⊆ {x} ∪ Vᶜ := by
      intro z hz
      by_cases hzV : z ∈ V
      · exact Or.inl (mem_singleton_iff.mpr
          (hiso z (hVU hzV) (mem_univ z) (hcellZero i z hz)))
      · exact Or.inr hzV
    obtain ⟨z, _, hzx, hzV⟩ :=
      isPreconnected_closed_iff.mp (D.analyticCell i).isPreconnected
        {x} Vᶜ isClosed_singleton hVopen.isClosed_compl hcover
        ⟨x, hx.1, mem_singleton x⟩ ⟨y, hy.1, hyV⟩
    exact hzV (by simpa only [mem_singleton_iff.mp hzx] using hxV)
  have hfin : (⋃ i : Fin D.count,
      {x | x ∈ D.cell i ∧ IsIsolatedZeroWithin F univ x}).Finite :=
    finite_iUnion fun i => (hcellSubsingleton i).finite
  apply hfin.subset
  intro x hx
  obtain ⟨i, hi⟩ := (D.cover x).mp hx.1
  exact mem_iUnion.mpr ⟨i, hi, hx.2⟩

end Hilbert16.Preparation
