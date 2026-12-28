import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TriangularGraphExtension
/-! # Regular graphs for successive analytic transfer states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

/-- Adjoin finitely many analytic transfer coordinates to an existing
implicit graph. Its old equations and restrictions are retained, and
the enlarged state Jacobian is triangular with the original diagonal
block and an identity block.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def terminalAnalyticGraphExtension {a d r : ℕ} (G : RegularGraph a d)
    (F : Space (a + d) → Space r)
    (hF : AnalyticOnNhd ℝ F G.ambient) : RegularGraph a (d + r) := by
  let old := terminalExtensionOldProjection a d r
  let new := terminalExtensionNewProjection a d r
  let branch := fun x => Fin.append (G.branch x) (F (terminalBranchLift G.branch x))
  let equation := fun z => Fin.append (G.equation (old z)) (new z - F (old z))
  let ambient := old ⁻¹' G.ambient
  have hold (x : Space a) (v : Space (d + r)) : old (Fin.append x v) =
      Fin.append x (firstBlockCLM d r v) := by
    simp [old, terminalExtensionOldProjection]
  have hnew (x : Space a) (v : Space (d + r)) : new (Fin.append x v) = lastBlockCLM d r v := by
    simp [new, terminalExtensionNewProjection]
  refine {
    base := G.base
    base_open := G.base_open
    branch := branch
    branch_analytic := ?_
    equation := equation
    ambient := ambient
    ambient_open := G.ambient_open.preimage old.continuous
    equation_analytic := ?_
    tied := ?_
    regular := ?_
    unique := ?_ }
  · intro x hx
    have hFc : AnalyticAt ℝ (fun y => F (terminalBranchLift G.branch y)) x :=
      (show AnalyticAt ℝ F (terminalBranchLift G.branch x) from hF _ (G.tied x hx).1).comp
        (f := terminalBranchLift G.branch) (terminalBranchLift_analytic _ x (G.branch_analytic x hx))
    exact terminalAppend_analytic _ _ x (G.branch_analytic x hx) hFc
  · intro z hz
    exact terminalAppend_analytic _ _ z
      ((G.equation_analytic _ hz).comp (old.analyticAt z))
      ((new.analyticAt z).sub ((hF _ hz).comp (old.analyticAt z)))
  · intro x hx
    refine ⟨?_, ?_⟩
    · change old (Fin.append x (branch x)) ∈ G.ambient
      simpa [branch, hold, terminalBranchLift] using (G.tied x hx).1
    · change equation (Fin.append x (branch x)) = 0
      simp only [equation, hold, hnew, branch, terminal_firstBlock_append, terminal_lastBlock_append]
      change Fin.append (G.equation (Fin.append x (G.branch x))) (F (terminalBranchLift G.branch x) -
        F (Fin.append x (G.branch x))) = 0
      rw [(G.tied x hx).2]
      ext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [terminalBranchLift]
  · intro x hx
    let E := fun y : Space d => G.equation (Fin.append x y)
    let f₀ := fun y : Space d => F (Fin.append x y)
    have hmap : AnalyticAt ℝ (fun y : Space d => Fin.append x y) (G.branch x) :=
      terminalAppend_analytic _ _ _ analyticAt_const analyticAt_id
    have hE : AnalyticAt ℝ E (G.branch x) := (G.equation_analytic _ (G.tied x hx).1).comp hmap
    have hf₀ : AnalyticAt ℝ f₀ (G.branch x) := (hF _ (G.tied x hx).1).comp hmap
    have heq : (fun v => equation (Fin.append x v)) =
        (fun v : Space (d + r) => Fin.append (E (firstBlockCLM d r v))
          (lastBlockCLM d r v - f₀ (firstBlockCLM d r v))) := by
      ext v
      simp [equation, hold, hnew, E, f₀]
    rw [heq]
    have hderiv := terminalTriangularExtension_hasFDerivAt E f₀ (G.branch x)
      (F (terminalBranchLift G.branch x)) _ _ hE.differentiableAt.hasFDerivAt hf₀.differentiableAt.hasFDerivAt
    rw [hderiv.fderiv]
    exact terminalTriangularExtension_bijective _ _ (G.regular x hx)
  · intro x hx v hv hz
    have hfirst := congrArg (firstBlockCLM d r) hz
    have hlast := congrArg (lastBlockCLM d r) hz
    change old (Fin.append x v) ∈ G.ambient at hv
    have heq : equation (Fin.append x v) =
        Fin.append (G.equation (Fin.append x (firstBlockCLM d r v)))
          (lastBlockCLM d r v - F (Fin.append x (firstBlockCLM d r v))) := by
      dsimp only [equation]
      rw [hold, hnew]
    rw [heq, terminal_firstBlock_append, map_zero] at hfirst
    rw [heq, terminal_lastBlock_append, map_zero] at hlast
    have hy := G.unique x hx (firstBlockCLM d r v) (by rwa [hold] at hv) hfirst
    have hz' : lastBlockCLM d r v = F (terminalBranchLift G.branch x) := by
      rw [hy] at hlast
      exact sub_eq_zero.mp hlast
    change v = Fin.append (G.branch x) (F (terminalBranchLift G.branch x))
    rw [← terminal_append_blocks v, hy, hz']

end Hilbert16.RawPackets
