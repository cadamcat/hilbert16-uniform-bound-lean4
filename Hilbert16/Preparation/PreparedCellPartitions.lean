import Hilbert16.Preparation.CellSubpartitions
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.PreparedFamilyRestriction
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
/-!
# Prepared cell partitions from prepared covers

A finite definable prepared cover of a definable base, together with a
compatible analytic cell decomposition of the finitely many cover members,
the base, and the nonzero scalar locus, yields an analytic cell partition
of the punctured base with a prepared family on every cell. Cells inside
the punctured base restrict a covering member; the finitely many remaining
cells are empty and use the empty preparation.
-/

namespace Hilbert16.Preparation

open Set

/-- The empty domain admits a prepared family for every function family,
with zero center and coefficients, side one, and constant unit one. -/
def PreparedFamily.empty {n N : ℕ} (f : Fin N → Space (n + 1) → ℝ) :
    PreparedFamily (∅ : Set (Space (n + 1))) f := by
  have hempty : GloballySubanalytic (∅ : Set (Space (n + 1))) := by
    have h := GloballySubanalytic.polynomial_lt
      (MvPolynomial.X (0 : Fin (n + 1))) (MvPolynomial.X (0 : Fin (n + 1)))
    convert h using 1
    ext x
    constructor
    · intro hx
      exact absurd hx (notMem_empty x)
    · intro hx
      have hlt : (MvPolynomial.eval x) (MvPolynomial.X (0 : Fin (n + 1))) <
          (MvPolynomial.eval x) (MvPolynomial.X (0 : Fin (n + 1))) := hx
      exact absurd hlt (lt_irrefl _)
  have hbasedef : GloballySubanalytic (parameterBase (∅ : Set (Space (n + 1)))) :=
    GloballySubanalytic.projection hempty
  refine
    { center := fun _ => 0
      centerDefinable := GloballySubanalyticOn.const hbasedef 0
      centerAnalytic := analyticOn_const
      side := 1
      sideSign := Or.inl rfl
      centerSign := fun z hz => absurd hz (notMem_empty z)
      centerClose := Or.inl (fun _ _ => rfl)
      coefficient := fun _ _ => 0
      coefficientDefinable := fun _ => GloballySubanalyticOn.const hbasedef 0
      coefficientAnalytic := fun _ => analyticOn_const
      coefficientZero := fun i => Or.inl (fun _ _ => rfl)
      exponent := fun _ => 0
      argumentCount := 0
      argumentCoefficient := Fin.elim0
      argumentDefinable := fun j => Fin.elim0 j
      argumentAnalytic := fun j => Fin.elim0 j
      argumentExponent := Fin.elim0
      unit := fun _ _ => 1
      unitNeighborhood := ⟨univ, isOpen_univ, subset_univ _,
        fun _ => ⟨analyticOnNhd_const, fun _ _ => zero_lt_one⟩⟩
      boundedArguments := fun _ _ j => Fin.elim0 j
      representation := fun _ z hz => absurd hz (notMem_empty z) }

/-- A finite prepared cover plus compatible cell decomposition gives a
prepared analytic cell partition of the punctured base. -/
theorem exists_prepared_cell_partition_of_cover
    {n N J : ℕ} (S : Set (Space (n + 1))) (f : Fin N → Space (n + 1) → ℝ)
    (A : Fin J → Set (Space (n + 1)))
    (hS : GloballySubanalytic S)
    (hAdef : ∀ k, GloballySubanalytic (A k))
    (hAcover : ∀ z ∈ S, ∃ k, z ∈ A k)
    (hAprep : ∀ k, Nonempty (PreparedFamily (A k) f))
    (hsets : CompatibleAnalyticCellDecomposition) :
    ∃ D : AnalyticCellPartition {z ∈ S | z (Fin.last n) ≠ 0},
      ∀ i, Nonempty (PreparedFamily (D.cell i) f) := by
  classical
  have hH : GloballySubanalytic {z : Space (n + 1) | z (Fin.last n) ≠ 0} := by
    have hZ := GloballySubanalytic.polynomial_eq (MvPolynomial.X (Fin.last n))
      (MvPolynomial.C (0 : ℝ))
    have hcomp := hZ.compl
    convert hcomp using 1
    ext z
    simp only [mem_setOf_eq, mem_compl_iff, MvPolynomial.eval_X,
      MvPolynomial.eval_C, ne_eq]
  obtain ⟨D, hD⟩ := hsets (n + 1) (J + 1 + 1) (Fin.snoc (Fin.snoc A S)
    {z : Space (n + 1) | z (Fin.last n) ≠ 0}) (by
      intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa only [Fin.snoc_last] using hH
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hS
        · simpa only [Fin.snoc_castSucc] using hAdef j)
  have hcompA (c : Fin D.count) (k : Fin J) :
      D.cell c ⊆ A k ∨ Disjoint (D.cell c) (A k) := by
    have h := hD c (Fin.castSucc (Fin.castSucc k))
    simpa only [Fin.snoc_castSucc] using h
  have hcompS (c : Fin D.count) :
      D.cell c ⊆ S ∨ Disjoint (D.cell c) S := by
    have h := hD c (Fin.castSucc (Fin.last J))
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h
  have hcompH (c : Fin D.count) :
      D.cell c ⊆ {z : Space (n + 1) | z (Fin.last n) ≠ 0} ∨
        Disjoint (D.cell c) {z : Space (n + 1) | z (Fin.last n) ≠ 0} := by
    have h := hD c (Fin.last (J + 1))
    simpa only [Fin.snoc_last] using h
  have hcompat : ∀ c, D.cell c ⊆ {z ∈ S | z (Fin.last n) ≠ 0} ∨
      Disjoint (D.cell c) {z ∈ S | z (Fin.last n) ≠ 0} := by
    intro c
    rcases hcompS c with hsub | hdis
    · rcases hcompH c with hsubH | hdisH
      · left
        intro z hz
        exact ⟨hsub hz, hsubH hz⟩
      · right
        exact hdisH.mono_right (fun z hz => hz.2)
    · right
      exact hdis.mono_right (fun z hz => hz.1)
  obtain ⟨E, e, _, hcell⟩ := D.exists_subpartition_of_compatible
    (subset_univ _) hcompat
  refine ⟨E, fun i => ?_⟩
  by_cases hne : (E.cell i).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hzS : z ∈ S := ((E.cover z).mpr ⟨i, hz⟩).1
    obtain ⟨k, hzk⟩ := hAcover z hzS
    have hsub : E.cell i ⊆ A k := by
      rw [hcell i]
      rcases hcompA (e i) k with h | h
      · exact h
      · exact False.elim
            ((Set.disjoint_left.mp h (hcell i ▸ hz)) hzk)
    obtain ⟨Q⟩ := hAprep k
    exact ⟨Q.restrict (E.definableCell i) hsub⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨PreparedFamily.empty f⟩

end Hilbert16.Preparation
