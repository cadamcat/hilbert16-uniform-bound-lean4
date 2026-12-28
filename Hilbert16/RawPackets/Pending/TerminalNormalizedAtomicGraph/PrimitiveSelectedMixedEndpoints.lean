import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedAdditiveACompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFastCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFiniteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedWholeMiddle
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual bounded mixed endpoint operations at original terminal inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def PrimitiveMixedEndpointControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  match P.model with
  | .mixed S C => Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∨
      ∃ (W : ℝ) (N : MixedChargeNormalization S)
        (V : MixedIntegerActualCall C N sequence
          (mixedBoundedWParameter S W (C.layout limit).2.2.1
            (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)),
        Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W) ∧
        V.WholeMiddle ∧ V.EndpointOperations
  | _ => True

/-- Original terminal working rooms construct BOTH bounded endpoint
operations after the SAME middle source and cut. Their common selected
sequence retains that source's independent chamber and open middle domain.
Completed reductions and every prior control are preserved.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem primitive_selected_mixed_endpoint_alternative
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
      (PrimitiveRemainingInfiniteMixedSourceRegime P sequence ∧
        PrimitiveMixedFastCenterControls P sequence ordinaryLimit ∧
        PrimitiveMixedIntegerSourceControls P sequence ordinaryLimit ∧
        PrimitiveMixedWholeMiddleControls P sequence ordinaryLimit ∧
        PrimitiveMixedEndpointControls P sequence ordinaryLimit) := by
  rcases primitive_selected_mixed_whole_middle_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | ⟨remaining,fastControls,sourceControls,middleControls⟩
  · exact Or.inl hdone
  · refine Or.inr ⟨remaining,fastControls,sourceControls,middleControls,?_⟩
    rcases P with ⟨K,model,library,stateRoom,working⟩
    cases model with
    | additiveA S C => trivial
    | additiveB S C => trivial
    | layer S C => trivial
    | stable S C => trivial
    | mixed S C =>
        rcases middleControls with hW | ⟨W,N,V,hW,whole⟩
        · exact Or.inl hW
        · exact Or.inr ⟨W,N,V,hW,whole,mixed_integer_actual_endpoint_operations V working
            admitted remaining.2 W hW whole⟩

end Hilbert16.RawPackets
