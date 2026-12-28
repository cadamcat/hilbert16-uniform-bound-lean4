import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitTriangularRegularity
/-! # Pullbacks of actual regular implicit graphs through independent argument slots -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

/-- Pull back the second implicit graph through actual arguments in the
first graph. The independent ambient keeps BOTH original restrictions and
both original equation families. Its state Jacobian has the two actual
invertible diagonal blocks, with all off-diagonal terms retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def terminalImplicitGraphPullback {a d b r : ℕ} (G : RegularGraph a d) (H : RegularGraph b r)
    (A : Space (a+d) →L[ℝ] Space b) : RegularGraph a (d+r) := by
  let old := terminalExtensionOldProjection a d r
  let inner := terminalImplicitGraphProjection (r := r) A
  let argument := terminalGraphArguments G A
  let branch := fun x => Fin.append (G.branch x) (H.branch (argument x))
  let equation := fun z => Fin.append (G.equation (old z)) (H.equation (inner z))
  let ambient := old ⁻¹' G.ambient ∩ inner ⁻¹' H.ambient
  have hinner (x : Space a) : inner (Fin.append x (branch x)) =
      Fin.append (argument x) (H.branch (argument x)) := by
    exact terminalImplicitGraphProjection_append A x _ _
  have hold (x : Space a) : old (Fin.append x (branch x)) = Fin.append x (G.branch x) := by
    exact terminalExtensionOldProjection_append x _ _
  refine {
    base := terminalImplicitGraphBase G H A
    base_open := terminalImplicitGraphBase_open G H A
    branch := branch
    branch_analytic := ?_
    equation := equation
    ambient := ambient
    ambient_open := (G.ambient_open.preimage old.continuous).inter
      (H.ambient_open.preimage inner.continuous)
    equation_analytic := ?_
    tied := ?_
    regular := ?_
    unique := ?_ }
  · intro x hx
    exact terminalAppend_analytic _ _ x (G.branch_analytic x hx.1)
      ((H.branch_analytic _ hx.2).comp (terminalGraphArguments_analytic G A x hx.1))
  · intro z hz
    exact terminalAppend_analytic _ _ z
      ((G.equation_analytic _ hz.1).comp (old.analyticAt z))
      ((H.equation_analytic _ hz.2).comp (inner.analyticAt z))
  · intro x hx
    refine ⟨⟨?_,?_⟩,?_⟩
    · change old _ ∈ G.ambient
      rw [hold]
      exact (G.tied x hx.1).1
    · change inner _ ∈ H.ambient
      rw [hinner]
      exact (H.tied _ hx.2).1
    · dsimp only [equation]
      rw [hold,hinner,(G.tied x hx.1).2,(H.tied _ hx.2).2]
      ext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  · intro x hx
    let E := fun y : Space d => G.equation (Fin.append x y)
    let F := fun v : Space (d+r) => H.equation (inner (Fin.append x v))
    let point := branch x
    have hmap : AnalyticAt ℝ (fun v : Space (d+r) => Fin.append x v) point :=
      terminalAppend_analytic _ _ _ analyticAt_const analyticAt_id
    have hE : AnalyticAt ℝ E (G.branch x) :=
      (G.equation_analytic _ (G.tied x hx.1).1).comp
        (terminalAppend_analytic _ _ _ analyticAt_const analyticAt_id)
    have hF : AnalyticAt ℝ F point :=
      (H.equation_analytic _ (by rw [hinner]; exact (H.tied _ hx.2).1)).comp
        ((inner.analyticAt _).comp hmap)
    have hE' : HasFDerivAt (fun v : Space (d+r) => E (firstBlockCLM d r v))
        ((fderiv ℝ E (G.branch x)).comp (firstBlockCLM d r)) point := by
      exact (show HasFDerivAt E (fderiv ℝ E (G.branch x)) (firstBlockCLM d r point) by
        simpa only [point,branch,terminal_firstBlock_append] using hE.differentiableAt.hasFDerivAt).comp _
          (firstBlockCLM d r).hasFDerivAt
    have heq : (fun v => equation (Fin.append x v)) =
        (fun v : Space (d+r) => Fin.append (E (firstBlockCLM d r v)) (F v)) := by
      funext v
      dsimp only [equation,E,F]
      rw [terminalExtensionOldProjection_slice]
    rw [heq,(terminalAppendFunctions_hasFDerivAt _ _ _ _ _ hE' hF.differentiableAt.hasFDerivAt).fderiv]
    apply terminalImplicitTriangularMap_bijective _ _ (G.regular x hx.1)
    have hstate : (fun w => fderiv ℝ F point (Fin.append (0 : Space d) w)) =
        fderiv ℝ (fun w => H.equation (Fin.append (argument x) w)) (H.branch (argument x)) := by
      funext w
      rw [show point = Fin.append (G.branch x) (H.branch (argument x)) from rfl,
        terminalAppendedState_fderiv F _ _ w hF.differentiableAt]
      congr 2
      funext v
      dsimp only [F,inner]
      rw [terminalImplicitGraphProjection_append]
      rfl
    rw [hstate]
    exact H.regular _ hx.2
  · intro x hx v hv hz
    have hfirst := congrArg (firstBlockCLM d r) hz
    have hlast := congrArg (lastBlockCLM d r) hz
    change old (Fin.append x v) ∈ G.ambient ∧ inner (Fin.append x v) ∈ H.ambient at hv
    change firstBlockCLM d r (equation (Fin.append x v)) = 0 at hfirst
    change lastBlockCLM d r (equation (Fin.append x v)) = 0 at hlast
    dsimp only [equation] at hfirst hlast
    rw [terminal_firstBlock_append,terminalExtensionOldProjection_slice] at hfirst
    rw [terminal_lastBlock_append,terminalImplicitGraphProjection_slice] at hlast
    have hy := G.unique x hx.1 (firstBlockCLM d r v)
      (by simpa only [old,terminalExtensionOldProjection_slice] using hv.1) hfirst
    have hz' : lastBlockCLM d r v = H.branch (argument x) := by
      apply H.unique (argument x) hx.2
      · change Fin.append (A (Fin.append x (G.branch x))) (lastBlockCLM d r v) ∈ H.ambient
        simpa only [inner,terminalImplicitGraphProjection_slice,hy] using hv.2
      · change H.equation (Fin.append (A (Fin.append x (G.branch x))) (lastBlockCLM d r v)) = 0
        simpa only [hy] using hlast
    change v = Fin.append (G.branch x) (H.branch (argument x))
    rw [← terminal_append_blocks v,hy,hz']

end Hilbert16.RawPackets
