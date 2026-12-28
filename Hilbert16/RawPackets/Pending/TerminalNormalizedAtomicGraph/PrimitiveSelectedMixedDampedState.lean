import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliarySequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBothLargeRatioData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundedWReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedPrepared
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFastCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedWholeMiddle
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual damped middle-state admission at original terminal inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def PrimitiveMixedDampedStateControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  match P.model with
  | .mixed S C => S.damped = false ∨ ∃ V : MixedDampedPreparedSource C sequence limit,
      MixedDampedCutStateMargins C V ∧ ∀ᶠ n in atTop,
        mixedDampedMiddleArguments C V.cut (sequence n) ∈ V.source.room.kernel.domain
  | _ => True

/-- Original terminal inputs and their working room construct both
small cut states and actual middle admission on the SAME previously
chosen source. Every previous reduction, control and auxiliary graph
survives.
Source: 08-mixed.tex:3–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem primitive_selected_mixed_damped_state_alternative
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
      (PrimitiveRemainingBothLargeSourceRegime P sequence ∧
        PrimitiveMixedFastCenterControls P sequence ordinaryLimit ∧
        PrimitiveMixedIntegerSourceControls P sequence ordinaryLimit ∧
        PrimitiveMixedWholeMiddleControls P sequence ordinaryLimit ∧
        PrimitiveMixedEndpointControls P sequence ordinaryLimit ∧
        PrimitiveMixedFullCompositionControls P sequence ordinaryLimit ∧
        PrimitiveMixedBothLargeRatioControls P sequence ∧
        PrimitiveMixedDampedPreparedControls P sequence ordinaryLimit ∧
        PrimitiveMixedDampedStateControls P sequence ordinaryLimit) := by
  rcases primitive_selected_mixed_damped_prepared_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | ⟨remaining,fast,source,middle,endpoint,full,ratioControls,prepared⟩
  · exact Or.inl hdone
  · apply Or.inr
    refine ⟨remaining,fast,source,middle,endpoint,full,ratioControls,prepared,?_⟩
    rcases P with ⟨K,model,library,stateRoom,working⟩
    cases model with
    | additiveA S C => trivial
    | additiveB S C => trivial
    | layer S C => trivial
    | stable S C => trivial
    | mixed S C =>
        cases hdamp : S.damped with
        | false => exact Or.inl hdamp
        | true =>
            obtain ⟨V,hmargins⟩ := mixed_damped_original_state_source C hdamp working sequence admitted
              ordinaryLimit ordinaryConverges ratioControls.1 ratioControls.2.1 ratioLimit
            exact Or.inr ⟨V,hmargins,mixed_damped_middle_arguments_admitted C hdamp V hmargins admitted⟩

end Hilbert16.RawPackets
