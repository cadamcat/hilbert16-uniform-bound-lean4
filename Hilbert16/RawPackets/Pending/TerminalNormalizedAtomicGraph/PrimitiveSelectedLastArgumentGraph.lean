import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastArgumentGraphControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointComplete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointInitial
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointNormalized
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedInfiniteRatioReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleChamber
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleStateGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The actual last endpoint argument graph at the original terminal caller -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def PrimitiveLastArgumentGraphControls {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a) : Prop :=
  match P.model with
  | .additiveA _ C => AdditiveAOriginalLastArgumentGraphControls C sequence
  | _ => True

/-- The last endpoint uses the actual middle-state input and the SAME
chosen pieces. Its finite, fast and residual independent arguments and
all old jets retain every preceding source and graph construction.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem primitive_selected_last_argument_graph_alternative
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => P.model.clock i (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock i (sequence n)) atTop atTop))
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop))
    (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop (𝓝 ordinaryLimit))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      (PrimitiveRemainingInfiniteRatioRegime P sequence ∧ PrimitiveMiddleChamberControls P sequence ∧
        PrimitiveEndpointActionControls P ∧ PrimitiveEndpointSourceControls P sequence ∧
        PrimitiveEndpointInitialControls P sequence ∧ PrimitiveEndpointNormalizedControls P sequence ∧
        PrimitiveEndpointCompleteControls P sequence ∧ PrimitiveFullCompositionControls P sequence ∧
        PrimitiveActionLogGraphControls P sequence ∧ PrimitiveActionLogJetControls P sequence ∧
        PrimitiveEndpointExpressionControls P sequence ∧ PrimitiveExtendedEndpointControls P sequence ∧
        PrimitiveEndpointArgumentControls P sequence ∧ PrimitiveFirstTransferGraphControls P sequence ∧
        PrimitiveFirstStateGraphControls P sequence ∧ PrimitiveMiddleArgumentGraphControls P sequence ∧ PrimitiveMiddleCallGraphControls P sequence ∧
        PrimitiveMiddleStateGraphControls P sequence ∧ PrimitiveLastArgumentGraphControls P sequence) := by
  rcases primitive_selected_middle_state_graph_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | hr
  · exact Or.inl hdone
  · rcases hr with ⟨remaining, middle, action, source, initial, normalized, complete, full,
      logs, jets, expressions, extended, arguments, transfer, state, middleArgs, middleCall, middleState⟩
    apply Or.inr
    refine ⟨remaining, middle, action, source, initial, normalized, complete, full,
      logs, jets, expressions, extended, arguments, transfer, state, middleArgs, middleCall, middleState, ?_⟩
    rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | additiveA S C => exact additiveA_original_last_argument_graph C sequence middleState
    | additiveB S C => trivial
    | layer S C => trivial
    | stable S C => trivial
    | mixed S C => trivial

end Hilbert16.RawPackets
