import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The actual finite first endpoint on one regular transfer graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- Appending the actual finite argument vector keeps the original
logarithmic and positive-ratio equations. The SAME ordinary operation is
admitted on the full new independent ambient, with every old jet encoded.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_first_finite_transfer_graph (A : ℝ) (hA : 1 < A)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) x ∈ Metric.ball op.center op.radius)
    (sequence : ℕ → Space a) :
    TerminalLocalTransferGraph (additiveAExtendedEndpointGraph C A hA) U
      (fun x => (AdditiveAEndpointPiece.finite op).value C A (additiveAFirstEndpoint S) (x, K.input x)) sequence := by
  let G := additiveAExtendedEndpointGraph C A hA
  have hGsub : U ⊆ G.base := hsub
  let r := S.ordinaryDimension + S.slow.count + 3 + 1
  let f := additiveAExtendedEndpointFiniteExpressions C Fin.elim0 A (additiveAFirstEndpoint S)
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  have hf (x : Space a) (hx : x ∈ U) : ∀ j, (f j).RegularAt (Fin.append x (G.branch x)) :=
    additiveAExtendedEndpointFiniteExpressions_regular C Fin.elim0 A hA _ _ (G.tied x (hGsub hx)).1
      (additiveAExtendedOriginalInputExpression_regular C Fin.elim0 _)
  let V := terminalExtensionNewProjection a (3 + 2) r ⁻¹' Metric.ball op.center op.radius
  have hV : IsOpen V := Metric.isOpen_ball.preimage (terminalExtensionNewProjection a (3 + 2) r).continuous
  have htied (x : Space a) (hx : x ∈ U) :
      Fin.append x ((terminalLocalGraphExtension G f U hU hGsub hf).branch x) ∈ V := by
    change terminalExtensionNewProjection a (3 + 2) r _ ∈ Metric.ball op.center op.radius
    rw [terminalLocalGraphExtension_branch, terminalExtensionNewProjection_append]
    change (fun j => (f j).eval (Fin.append x (G.branch x))) ∈ Metric.ball op.center op.radius
    rw [additiveAFirstEndpointFiniteExpressions_eval C Fin.elim0 A hA (hsub hx)]
    exact hop x hx
  let P : Fin 0 → PrimitiveCall ((a + (3 + 2)) + r) := Fin.elim0
  let e : TerminalExpression P := .analytic r op (fun j => .coordinate (j.natAdd (a + (3 + 2))))
  apply terminal_local_transfer_graph G (additiveAExtendedEndpointEquations C A)
    (fun z hz => additiveAExtendedEndpointEquations_finite C A hA z hz)
    (additiveAExtendedEndpointPartials C Fin.elim0 A)
    (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
    (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
    f U hU hGsub hf V hV htied P e ?_ (fun _ _ j => Fin.elim0 j) _ ?_ sequence
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  · intro z hz
    refine ⟨fun _ => trivial, ?_⟩
    change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈
      Metric.ball op.center op.radius
    rw [terminalFlattenCoordinates_last]
    exact hz.2
  · intro x hx
    change op.value (fun j => (terminalGraphLift f (terminalBranchLift G.branch x)) (j.natAdd (a + (3 + 2)))) = _
    simp only [terminalGraphLift, Fin.append_right]
    change op.value (fun j => (f j).eval (Fin.append x (G.branch x))) = _
    rw [additiveAExtendedEndpointFiniteExpressions_eval C Fin.elim0 A hA _ _ (hsub hx),
      additiveAExtendedOriginalInputExpression_eval C Fin.elim0 A hA (hsub hx)]
    rfl

end Hilbert16.RawPackets
