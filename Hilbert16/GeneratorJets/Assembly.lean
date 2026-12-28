import Lean
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Matching.Clearing.AnalyticQuotientData
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.Clearing.LiftedGeneratorJets
import Hilbert16.Blueprint.Matching.JetLifts.BoundedGeneratorJetLift
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.GeneratorJets.Compiler
import Hilbert16.GeneratorJets.CoreDefs
import Hilbert16.GeneratorJets.SplitStatements
/-!
# Assembly of bounded terminal generator jets

This construction packages the finite enlarged limit and the analytic quotient
representations of its equation and margin jets.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology
open ReindexCorner

variable {a n m extra : ℕ} {S : Blueprint.OpenSystem a n m}
  (E : Blueprint.TerminalSystem S) (G : S.Generated extra)
  {sequence : ℕ → Blueprint.Space (a + n + extra)}
  (C : Blueprint.BoundedTerminalJetCorner E G sequence)

open ReindexCorner.AnalyticStage
open ReindexCorner.AnalyticStage.GraphStage

private noncomputable def equationQuotient (j : Fin m) (w : JetWord G) :
    Blueprint.AnalyticQuotientData (LimitStage.limFull E G C) where
  numerator := (jetQuotEq E G C j w).1
  denominator := (jetQuotEq E G C j w).2.1
  numerator_analytic := GraphStage.jetQuotEq_spec E G C j w |>.1
  denominator_analytic := GraphStage.jetQuotEq_spec E G C j w |>.2.1

private noncomputable def marginQuotient (j : Fin S.marginCount) (w : JetWord G) :
    Blueprint.AnalyticQuotientData (LimitStage.limFull E G C) where
  numerator := (jetQuotMg E G C j w).1
  denominator := (jetQuotMg E G C j w).2.1
  numerator_analytic := GraphStage.jetQuotMg_spec E G C j w |>.1
  denominator_analytic := GraphStage.jetQuotMg_spec E G C j w |>.2.1

private theorem liftedNeighborhood_open :
    IsOpen (liftedNeighborhood E G C) := by
  classical
  have hEq : IsOpen (⋂ j : Fin m, ⋂ w : JetWord G,
      (jetQuotEq E G C j w).2.2) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro w
    exact (GraphStage.jetQuotEq_spec E G C j w).2.2.1
  have hMg : IsOpen (⋂ j : Fin S.marginCount, ⋂ w : JetWord G,
      (jetQuotMg E G C j w).2.2) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro w
    exact (GraphStage.jetQuotMg_spec E G C j w).2.2.1
  simpa [liftedNeighborhood] using hEq.inter hMg

private theorem limFull_mem_liftedNeighborhood :
    LimitStage.limFull E G C ∈ liftedNeighborhood E G C := by
  classical
  simp only [liftedNeighborhood, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · intro j w
    exact (GraphStage.jetQuotEq_spec E G C j w).2.2.2.1
  · intro j w
    exact (GraphStage.jetQuotMg_spec E G C j w).2.2.2.1

private theorem word_mem (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) : w ∈ ReindexCorner.RpowElim.allBigWords G := by
  classical
  simp only [RpowElim.allBigWords, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨w.length, Nat.lt_succ_of_le hw,
    (fun i : Fin w.length => w[i.val]), ?_⟩
  exact List.ofFn_getElem

structure AssemblyGraphData where
  graph : Blueprint.RegularGraph (a + n + extra) (addC_full2 E G C)
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  graph_admissible : ∀ q, sequence (subsequence q) ∈ graph.base
  converges : Tendsto
    (fun q => Fin.append (sequence (subsequence q))
      (graph.branch (sequence (subsequence q))))
    atTop (nhds (LimitStage.limFull E G C))
  base_subset : ∀ x, x ∈ graph.base → x ∈ GraphStage.graphBase E G C
  branch_eq : ∀ x, graph.branch x = GraphStage.graphBranch E G C x
  equation_analytic : AnalyticAt ℝ graph.equation (LimitStage.limFull E G C)

private noncomputable def assembledLift (L : AssemblyGraphData E G C) :
    Blueprint.BoundedGeneratorJetLift G sequence := by
  classical
  let H := L.graph
  let φ := L.subsequence
  refine {
    subsequence := φ
    strictMono := L.strictMono
    added := addC_full2 E G C
    graph := H
    graph_admissible := L.graph_admissible
    limit := LimitStage.limFull E G C
    converges := L.converges
    jets := ?_ }
  · refine {
      neighborhood := liftedNeighborhood E G C
      neighborhood_open := liftedNeighborhood_open E G C
      contains := limFull_mem_liftedNeighborhood E G C
      graph_analytic := L.equation_analytic
      equationJet := fun j w hw => equationQuotient E G C j ⟨w, word_mem G w hw⟩
      marginJet := fun j w hw => marginQuotient E G C j ⟨w, word_mem G w hw⟩
      equation_identity := ?_
      margin_identity := ?_ }
    · intro j w hw x _hxG hxBase hxN
      have hxM : ReindexCorner.JetReduction.BaseM E G C x := by
        exact GraphStage.graphBase_mem_public E G C x (L.base_subset x hxBase)
      have wmem := word_mem G w hw
      let jw : JetWord G := ⟨w, wmem⟩
      have hlift : Fin.append x (H.branch x) = liftM_full2 E G C x := by
        rw [L.branch_eq x]
        rfl
      have hxLift : liftM_full2 E G C x ∈ liftedNeighborhood E G C := by
        rw [← hlift]
        exact hxN
      have hxW : liftM_full2 E G C x ∈ (jetQuotEq E G C j jw).2.2 := by
        have hh := hxLift.1
        exact (Set.mem_iInter.mp (Set.mem_iInter.mp hh j)) jw
      have hreg := GraphStage.jetExprEqFull2_regular_public E G C j w hw x hxM
      have hquot := (GraphStage.jetQuotEq_spec E G C j jw).2.2.2.2 x hxM hxW hreg
      have heval := GraphStage.jetExprEqFull2_eval_public E G C j w hw x hxM
      refine ⟨?_, ?_⟩
      · simpa [equationQuotient, jw, hlift] using hquot.2
      · simpa [equationQuotient, jw, hlift] using heval.symm.trans hquot.1
    · intro j w hw x _hxG hxBase hxN
      have hxM : ReindexCorner.JetReduction.BaseM E G C x := by
        exact GraphStage.graphBase_mem_public E G C x (L.base_subset x hxBase)
      have wmem := word_mem G w hw
      let jw : JetWord G := ⟨w, wmem⟩
      have hlift : Fin.append x (H.branch x) = liftM_full2 E G C x := by
        rw [L.branch_eq x]
        rfl
      have hxLift : liftM_full2 E G C x ∈ liftedNeighborhood E G C := by
        rw [← hlift]
        exact hxN
      have hxW : liftM_full2 E G C x ∈ (jetQuotMg E G C j jw).2.2 := by
        have hh := hxLift.2
        exact (Set.mem_iInter.mp (Set.mem_iInter.mp hh j)) jw
      have hreg := GraphStage.jetExprMgFull2_regular_public E G C j w hw x hxM
      have hquot := (GraphStage.jetQuotMg_spec E G C j jw).2.2.2.2 x hxM hxW hreg
      have heval := GraphStage.jetExprMgFull2_eval_public E G C j w hw x hxM
      refine ⟨?_, ?_⟩
      · simpa [marginQuotient, jw, hlift] using hquot.2
      · simpa [marginQuotient, jw, hlift] using heval.symm.trans hquot.1

theorem assemblyStatement_of_graphData
    (L : AssemblyGraphData E G C) : assemblyStatement E G C := by
  intro _
  exact ⟨assembledLift E G C L⟩

end Hilbert16.GeneratorJets
