import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompleteKernelGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastTransferGraphControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompleteKernelBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompleteKernelGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # A complete additive boundary reduction from the actual sequential graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

/-- The actual selected composition supplies the finite rewriting of
every requested old jet. Its divergent original outer clock is retained
as one triangular graph coordinate, with the same actual source calls,
libraries and independent chambers on a single fixed tail.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_infinite_ratio_graph_source_reduction {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (controls : AdditiveAOriginalLastTransferGraphControls C sequence)
    (outer : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨η₀, hη₀, Q, A, hA, σ, hσ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, last⟩ := controls
  obtain ⟨pieces, hpieces, hopen, htail, graph⟩ :=
    additiveA_complete_graph_from_last_transfer C Q A hA (sequence ∘ σ) last
  let L : Space a →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)
  have hlarge : Tendsto (fun n => L ((sequence ∘ σ) n)) atTop atTop := outer.comp hσ.tendsto_atTop
  obtain ⟨R, sources, regimes⟩ := complete_kernel_graph_large_linear_reduction K
    (additiveACompositionDomain C Q A pieces) (fun _ hx => hx.1.1.1)
    (sequence ∘ σ) htail graph L hlarge words
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := σ ∘ R.subsequence
    strictMono := hσ.comp R.strictMono
    rewriting := R.rewriting
    admissible := R.admissible
    alternative := R.alternative }
  exact ⟨B, sources, regimes⟩

end Hilbert16.RawPackets
