import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphValueJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The last transfer and all old jets on the actual sequential graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

/-- The same admitted last argument ambient retains every preceding
equation, source and old branch derivative. Its explicit ordinary value
or same-source call gives the last transfer and every old jet.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
def LastEndpointTransferData {a d calls : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (right : Bool) (piece : AdditiveAEndpointPiece S)
    (G : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
    (E : Fin d → TerminalExpression P) (H : Fin a → Fin d → TerminalExpression P) (ι : Fin (a + (3 + 2)) ↪ Fin (a + d))
    (v : TerminalExpression P) (value : Space a → ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ L : RegularGraph a d,
    L.base = G.base ∧ L.branch = G.branch ∧ L.equation = G.equation ∧ L.ambient ⊆ G.ambient ∧
    (∀ z ∈ L.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = L.equation z j) ∧
    (∀ z ∈ L.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain) ∧
    (∀ z ∈ L.ambient, ∀ i j, (H i j).RegularAt z) ∧
    (∀ x ∈ L.base, ∀ i j, (H i j).eval (Fin.append x (L.branch x)) = fderiv ℝ L.branch x (Pi.single i 1) j) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library) ∧
    (∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (L.branch (sequence n))))) ∧
    (∀ z ∈ L.ambient, ∀ j, (additiveAProjectedEndpointFinite C P ι A right v j).RegularAt z) ∧
    (∀ z ∈ L.ambient, ∀ j, (additiveAProjectedEndpointFast C P ι A right v j).RegularAt z) ∧
    (∀ x ∈ G.base,
      (fun j => (additiveAProjectedEndpointFinite C P ι A right v j).eval (Fin.append x (L.branch x))) =
        additiveAEndpointFiniteStateArguments C A right (x, value x) ∧
      (fun j => (additiveAProjectedEndpointFast C P ι A right v j).eval (Fin.append x (L.branch x))) =
        additiveAEndpointFastStateArguments C A right (x, value x)) ∧
    (∀ z ∈ L.ambient, ∀ word j,
      (terminalBranchJet H word (additiveAProjectedEndpointFinite C P ι A right v j)).RegularAt z) ∧
    (∀ z ∈ L.ambient, ∀ word j,
      (terminalBranchJet H word (additiveAProjectedEndpointFast C P ι A right v j)).RegularAt z) ∧
    (∀ word j x, x ∈ G.base →
      (terminalBranchJet H word (additiveAProjectedEndpointFinite C P ι A right v j)).eval (Fin.append x (L.branch x)) =
        independentJet word (fun y => additiveAEndpointFiniteStateArguments C A right (y, value y) j) x) ∧
    (∀ word j x, x ∈ G.base →
      (terminalBranchJet H word (additiveAProjectedEndpointFast C P ι A right v j)).eval (Fin.append x (L.branch x)) =
        independentJet word (fun y => additiveAEndpointFastStateArguments C A right (y, value y) j) x) ∧
    match piece with
    | .finite op => (∀ z ∈ L.ambient,
        (fun j => (additiveAProjectedEndpointFinite C P ι A right v j).eval z) ∈ Metric.ball op.center op.radius) ∧
        TerminalGraphValueJets L P H
          (.analytic _ op (additiveAProjectedEndpointFinite C P ι A right v))
          (fun x => (AdditiveAEndpointPiece.finite op).value C A right (x, value x))
    | .large _ _ _ Q D₀ op =>
        (∀ z ∈ L.ambient, ∀ j, (additiveAProjectedEndpointResidual C P ι A right D₀ op v j).RegularAt z) ∧
        (∀ z ∈ L.ambient,
          (fun j => (additiveAProjectedEndpointResidual C P ι A right D₀ op v j).eval z) ∈ Q.room.kernel.domain) ∧
        (∀ x ∈ G.base,
          (fun j => (additiveAProjectedEndpointResidual C P ι A right D₀ op v j).eval (Fin.append x (L.branch x))) =
            additiveAEndpointResidualStateArguments C A right D₀ op (x, value x)) ∧
        (∀ z ∈ L.ambient, ∀ word j,
          (terminalBranchJet H word (additiveAProjectedEndpointResidual C P ι A right D₀ op v j)).RegularAt z) ∧
        (∀ word j x, x ∈ G.base →
          (terminalBranchJet H word (additiveAProjectedEndpointResidual C P ι A right D₀ op v j)).eval (Fin.append x (L.branch x)) =
            independentJet word (fun y => additiveAEndpointResidualStateArguments C A right D₀ op (y, value y) j) x) ∧
        TerminalSourceCallGraph L P Q.call (additiveAProjectedEndpointResidual C P ι A right D₀ op v)
          (fun x => (AdditiveAEndpointPiece.large _ _ _ Q D₀ op).value C A right (x, value x)) sequence

end Hilbert16.RawPackets
