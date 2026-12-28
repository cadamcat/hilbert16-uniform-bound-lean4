import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstFiniteTransferGraph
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFlattenedGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual source calls on the first endpoint's single regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {center : Space (S.ordinaryDimension + S.slow.count + 2)}
  (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center) (Q : StableResidualSource B)

/-- The actual residual arguments become separate graph coordinates. The
new primitive reads only those coordinates, on its SAME source library
and independent clock chamber, while old finite jets use the full graph
chain rule. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_first_large_transfer_graph (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈ Metric.ball op.center op.radius)
    (hsource : ∀ x ∈ U, additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op x ∈ Q.room.kernel.domain)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op (sequence n))) :
    TerminalLocalTransferGraph (additiveAExtendedEndpointGraph C A hA) U
      (fun x => (AdditiveAEndpointPiece.large center b B Q D op).value C A (additiveAFirstEndpoint S) (x, K.input x)) sequence := by
  let G := additiveAExtendedEndpointGraph C A hA
  have hGsub : U ⊆ G.base := hsub
  let r := ((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1
  let f := additiveAExtendedEndpointResidualExpressions C Fin.elim0 A (additiveAFirstEndpoint S) D op
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  have hf (x : Space a) (hx : x ∈ U) : ∀ j, (f j).RegularAt (Fin.append x (G.branch x)) := by
    apply additiveAExtendedEndpointResidualExpressions_regular C Fin.elim0 A hA _ D op _
      (G.tied x (hGsub hx)).1 (additiveAExtendedOriginalInputExpression_regular C Fin.elim0 _)
    · rw [additiveAExtendedEndpointClockExpression_eval C Fin.elim0 A hA _ (hsub hx)]
      exact (additiveAEndpointActionLength_positive C A hA _ (hsub hx)).ne'
    · rw [additiveAFirstEndpointFastExpressions_eval C Fin.elim0 A hA (hsub hx)]
      exact hop x hx
  let L := terminalLocalGraphExtension G f U hU hGsub hf
  let V := terminalExtensionNewProjection a (3 + 2) r ⁻¹' Q.room.kernel.domain
  have hV : IsOpen V := Q.room.kernel.domain_open.preimage (terminalExtensionNewProjection a (3 + 2) r).continuous
  have htied (x : Space a) (hx : x ∈ U) : Fin.append x (L.branch x) ∈ V := by
    change terminalExtensionNewProjection a (3 + 2) r _ ∈ Q.room.kernel.domain
    rw [terminalLocalGraphExtension_branch, terminalExtensionNewProjection_append]
    change (fun j => (f j).eval (Fin.append x (G.branch x))) ∈ Q.room.kernel.domain
    rw [additiveAFirstEndpointResidualExpressions_eval C Fin.elim0 A hA D op (hsub hx)]
    exact hsource x hx
  let P : Fin 1 → PrimitiveCall ((a + (3 + 2)) + r) := fun _ => stableResidualGraphCall Q
  have harg (n : ℕ) : (terminalFlattenCall (P 0)).arguments (Fin.append (sequence n) (L.branch (sequence n))) =
      additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op (sequence n) := by
    rw [terminalFlattenCall_arguments, terminalLocalGraphExtension_flatten]
    exact (stableResidualGraphCall_arguments (a := a + (3 + 2)) Q
      (terminalBranchLift G.branch (sequence n)) (terminalExplicitBranch f (terminalBranchLift G.branch (sequence n)))).trans
        (additiveAFirstEndpointResidualExpressions_eval C Fin.elim0 A hA D op (hbase n))
  let newRoom := stableResidualFlattenedGraphRoom (a := a) (d := 3 + 2) Q _ _ room harg
  apply terminal_local_transfer_graph G (additiveAExtendedEndpointEquations C A)
    (fun z hz => additiveAExtendedEndpointEquations_finite C A hA z hz)
    (additiveAExtendedEndpointPartials C Fin.elim0 A)
    (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
    (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
    f U hU hGsub hf V hV htied P (.primitive 0 []) ?_ ?_ _ ?_ sequence
    (fun _ => Q.sources) (fun _ => ⟨.large newRoom⟩)
  · intro z hz
    change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈ Q.room.kernel.domain
    rw [terminalFlattenCoordinates_last]
    exact hz.2
  · intro z hz j
    rw [terminalFlattenCall_arguments]
    change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈ Q.room.kernel.domain
    rw [terminalFlattenCoordinates_last]
    exact hz.2
  · intro x hx
    change Q.room.kernel.transfer ((stableResidualGraphCall Q).arguments (terminalGraphLift f (terminalBranchLift G.branch x))) =
      Q.room.kernel.transfer (additiveAEndpointResidualStateArguments C A (additiveAFirstEndpoint S) D op (x, K.input x))
    have hargs := additiveAExtendedEndpointResidualExpressions_eval C Fin.elim0 A hA (additiveAFirstEndpoint S) D op
      (additiveAExtendedOriginalInputExpression C Fin.elim0) (hsub hx)
    rw [additiveAExtendedOriginalInputExpression_eval C Fin.elim0 A hA (hsub hx)] at hargs
    exact congrArg Q.room.kernel.transfer ((stableResidualGraphCall_arguments (a := a + (3 + 2)) Q
      (terminalBranchLift G.branch x) (terminalExplicitBranch f (terminalBranchLift G.branch x))).trans hargs)

end Hilbert16.RawPackets
