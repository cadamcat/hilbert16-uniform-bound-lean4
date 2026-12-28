import Hilbert16.Preparation.CylinderPartitions
import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.GraphPartitions
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
/-!
# Root partitions from definable analytic coefficients

Simple interior roots of a polynomial family with definable analytic
coefficients give finite analytic partitions of their root relation and
compatible partitions of the full parameter cylinder.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- A polynomial family with definable analytic coefficients has a degree-bounded partition
of its simple interior roots in a compact definable window. -/
theorem IsAnalyticCell.exists_polynomial_root_partition_of_definable_coefficients {n d : ℕ}
    {P : Space n → Polynomial ℝ} {B : Set (Space n)} {K : Set ℝ}
    (hB : IsAnalyticCell B)
    (hcoeffdef : ∀ k : Fin (d + 1),
      GloballySubanalyticOn B (fun x => (P x).coeff k.val))
    (hcoeff : ∀ k, AnalyticOnNhd ℝ (fun x => (P x).coeff k) B)
    (hdeg : ∀ a ∈ B, ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : ∀ a ∈ B, P a ≠ 0) (hK : IsCompact K)
    (hKdef : GloballySubanalytic {u : Space 1 | u 0 ∈ K})
    (hsimple : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → b ∈ interior K) :
    ∃ D : AnalyticCellPartition {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
        (P (Fin.init z)).eval (z (Fin.last n)) = 0}, D.count ≤ d := by
  have hrelation := globallySubanalytic_polynomialFamily_rootRelation
    hB.globallySubanalytic hcoeffdef (fun a ha => (hdeg a ha).self_of_nhds) hKdef
  exact hB.exists_polynomial_root_partition hB.globallySubanalytic
    hcoeff hdeg hne hK hsimple hinterior hrelation

/-- The cylinder of a definable analytic polynomial family has a degree-bounded analytic
partition compatible with its simple interior roots in a compact definable window. -/
theorem IsAnalyticCell.exists_polynomial_cylinder_partition {n d : ℕ}
    {P : Space n → Polynomial ℝ} {B : Set (Space n)} {K : Set ℝ}
    (hB : IsAnalyticCell B)
    (hcoeffdef : ∀ k : Fin (d + 1),
      GloballySubanalyticOn B (fun x => (P x).coeff k.val))
    (hcoeff : ∀ k, AnalyticOnNhd ℝ (fun x => (P x).coeff k) B)
    (hdeg : ∀ a ∈ B, ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : ∀ a ∈ B, P a ≠ 0) (hK : IsCompact K)
    (hKdef : GloballySubanalytic {u : Space 1 | u 0 ∈ K})
    (hsimple : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → b ∈ interior K) :
    ∃ D : AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ B},
      D.count ≤ 2 * d + 1 ∧
        ∀ k, D.cell k ⊆ {z : Space (n + 1) |
          Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
            (P (Fin.init z)).eval (z (Fin.last n)) = 0} ∨
          Disjoint (D.cell k) {z : Space (n + 1) |
            Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
              (P (Fin.init z)).eval (z (Fin.last n)) = 0} := by
  classical
  have hrelation := globallySubanalytic_polynomialFamily_rootRelation
    hB.globallySubanalytic hcoeffdef (fun a ha => (hdeg a ha).self_of_nhds) hKdef
  obtain ⟨c, g, hcard, hg, hsheets⟩ :=
    hB.exists_ordered_polynomial_root_cells hB.globallySubanalytic
      hcoeff hdeg hne hK hsimple hinterior hrelation
  obtain ⟨D, hcount, hcompatible⟩ := exists_ordered_cylinder_partition hB g
    (fun i => (hg i).1) (fun i => (hg i).2.1.analyticOn)
    (fun x hx => (hsheets x hx).1)
  let G : Fin c → Set (Space (n + 1)) := fun i =>
    {z | Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)}
  refine ⟨D, by omega, ?_⟩
  intro k
  by_cases hsome : ∃ i, D.cell k ⊆ G i
  · obtain ⟨i, hi⟩ := hsome
    left
    intro z hz
    obtain ⟨hbase, hvalue⟩ := hi hz
    have hroot := (hsheets (Fin.init z) hbase).2.1 i
    rw [← hvalue] at hroot
    exact ⟨hbase, hroot⟩
  · right
    apply Set.disjoint_left.mpr
    intro z hz hroot
    obtain ⟨i, hi⟩ := ((hsheets (Fin.init z) hroot.1).2.2 _ hroot.2.1).mp hroot.2.2
    have hgraph : z ∈ G i := ⟨hroot.1, hi.symm⟩
    rcases hcompatible k i with hsub | hdisj
    · exact hsome ⟨i, hsub⟩
    · exact Set.disjoint_left.mp hdisj hz hgraph

end Hilbert16.Preparation
