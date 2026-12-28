import Hilbert16.Preparation.CellSubpartitions
import Hilbert16.Preparation.Cells
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.GraphPartitionTests
import Hilbert16.Preparation.GraphProjectionCompatibility
import Hilbert16.Preparation.GraphProjections
import Hilbert16.Preparation.PolynomialSignPartitions
import Hilbert16.Preparation.Statements
/-!
# Analytic function refinement from cell decomposition of sets

Compatible analytic cylindrical decomposition for definable sets gives
analytic refinement for finite definable function families. Induction on
the number of functions lifts the last function to its graph, applies
refinement to the remaining functions, and projects the graph cells.
-/

namespace Hilbert16.Preparation

open Set

/-- Compatible analytic cylindrical decomposition for finite definable set families. -/
def CompatibleAnalyticCellDecomposition : Prop :=
  ∀ (n M : ℕ) (S : Fin M → Set (Space n)),
    (∀ i, GloballySubanalytic (S i)) →
      ∃ D : AnalyticCellPartition (univ : Set (Space n)),
        ∀ c i, D.cell c ⊆ S i ∨ Disjoint (D.cell c) (S i)

/-- Analytic cell decomposition of sets supplies analytic refinement
and constant signs for finite definable function families. -/
theorem analyticCellRefinement_of_compatibleAnalyticCellDecomposition
    (hsets : CompatibleAnalyticCellDecomposition) : AnalyticCellRefinement := by
  intro n M N
  induction N generalizing n M with
  | zero =>
      intro S f hS _hf
      obtain ⟨D, hD⟩ := hsets n M S hS
      exact ⟨D, hD, fun _ i => Fin.elim0 i⟩
  | succ N ih =>
      intro S f hS hf
      let G : Set (Space (n + 1)) :=
        {z | z (Fin.last n) = f (Fin.last N) (Fin.init z)}
      let Z : Set (Space (n + 1)) := {z | z (Fin.last n) = 0}
      let S' : Fin M → Set (Space (n + 1)) := fun i => {z | Fin.init z ∈ S i}
      let F : Fin N → Space (n + 1) → ℝ := fun i z => f i.castSucc (Fin.init z)
      let T : Fin 2 → Set (Space (n + 1)) := Fin.cons G (fun _ : Fin 1 => Z)
      let A : Fin (M + 2) → Set (Space (n + 1)) := Fin.append S' T
      have hG : GloballySubanalytic G := by
        simpa only [GloballySubanalyticOn, mem_univ, true_and, G] using hf (Fin.last N)
      have hZ : GloballySubanalytic Z := by
        simpa only [Z, MvPolynomial.eval_X, MvPolynomial.eval_C] using
          GloballySubanalytic.polynomial_eq (MvPolynomial.X (Fin.last n))
            (MvPolynomial.C (0 : ℝ))
      have hS' (i : Fin M) : GloballySubanalytic (S' i) :=
        (hS i).coordinatePreimage Fin.castSucc
      have hF (i : Fin N) : GloballySubanalyticOn univ (F i) := by
        have h : GloballySubanalyticOn univ
            (fun z : Space (n + 1) => f i.castSucc (fun j => z j.castSucc)) := by
          simpa only [mem_univ, ofPred_true] using
            (hf i.castSucc).coordinatePreimage (m := n + 1) Fin.castSucc
        exact h
      have hT (i : Fin 2) : GloballySubanalytic (T i) := by
        refine Fin.cases ?_ (fun _ => ?_) i
        · simpa only [T, Fin.cons_zero] using hG
        · simpa only [T, Fin.cons_succ] using hZ
      have hA (i : Fin (M + 2)) : GloballySubanalytic (A i) := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [A, Fin.append_left] using hS' j
        · simpa only [A, Fin.append_right] using hT j
      obtain ⟨D, hDsets, hDfun⟩ := ih (n + 1) (M + 2) A F hA hF
      have hDG (c : Fin D.count) : D.cell c ⊆ G ∨ Disjoint (D.cell c) G := by
        simpa only [A, Fin.append_right, T, Fin.cons_zero] using
          hDsets c (Fin.natAdd M (0 : Fin 2))
      obtain ⟨E, e, _hcount, hcell⟩ :=
        D.exists_subpartition_of_compatible (subset_univ G) hDG
      have hgraph : ∀ z ∈ G, z (Fin.last n) = f (Fin.last N) (Fin.init z) :=
        fun _ hz => hz
      have htests (c : Fin E.count) (i : Fin N) :
          AnalyticOn ℝ (fun z => f i.castSucc (Fin.init z)) (E.cell c) ∧
          HasConstantSign (fun z => f i.castSucc (Fin.init z)) (E.cell c) := by
        rw [hcell c]
        exact hDfun (e c) i
      obtain ⟨P, _hPcount, hparent, hfa, hga⟩ :=
        E.exists_graph_projection_with_signs graph_partition_projection_proof
          (f (Fin.last N)) hgraph (fun i : Fin N => f i.castSucc) htests
      have hcompatE (c : Fin E.count) (i : Fin M) :
          E.cell c ⊆ {z | Fin.init z ∈ S i} ∨
          Disjoint (E.cell c) {z | Fin.init z ∈ S i} := by
        rw [hcell c]
        simpa only [A, Fin.append_left, S'] using hDsets (e c) (Fin.castAdd 2 i)
      have hcompatP := E.compatible_of_projected_parents P hparent S hcompatE
      have hsignE (c : Fin E.count) :
          HasConstantSign (fun z => z (Fin.last n)) (E.cell c) := by
        apply hasConstantSign_of_isPreconnected (E.analyticCell c).isPreconnected
          (continuous_apply (Fin.last n)).continuousOn
        have hEZ : E.cell c ⊆ Z ∨ Disjoint (E.cell c) Z := by
          rw [hcell c]
          simpa only [A, Fin.append_right, T, Fin.cons_succ] using
            hDsets (e c) (Fin.natAdd M (Fin.succ (0 : Fin 1)))
        rcases hEZ with hzero | hdis
        · exact Or.inl (fun z hz => hzero hz)
        · exact Or.inr (fun z hz hzero => hdis.notMem_of_mem_left hz hzero)
      have hsignP (c : Fin P.count) :
          HasConstantSign (f (Fin.last N)) (P.cell c) := by
        obtain ⟨j, hj⟩ := hparent c
        rw [hj]
        apply (hsignE j).of_last_of_graph
        intro z hz
        exact hgraph z ((E.cover z).mpr ⟨j, hz⟩)
      have hbaseG : parameterBase G = (univ : Set (Space n)) := by
        ext p
        simp [parameterBase, G]
      rw [← hbaseG]
      refine ⟨P, hcompatP, ?_⟩
      intro c j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact ⟨hfa c, hsignP c⟩
      · exact hga c i

end Hilbert16.Preparation
