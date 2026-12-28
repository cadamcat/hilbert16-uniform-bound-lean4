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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFiniteLengthBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedAdditiveACompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedDampedFast
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Complete reductions at every bounded mixed length -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- After bounded mixed lengths are reduced, every remaining mixed
passage has its original length tending to infinity. -/
def PrimitiveRemainingInfiniteMixedSourceRegime {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  PrimitiveRemainingLargeSourceRegime P sequence ∧
    match P.model with
    | .mixed _ C => Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop
    | _ => True

/-- Original selected clocks and ordinary limits produce a complete
finite source-backed reduction for every finite-length mixed corner,
including divergent damping. All remaining mixed lengths diverge.
Source: 10-terminal.tex:890–945,973–1029,1085–1105;
11-counting.tex:724–778,838–871. -/
theorem primitive_selected_mixed_finite_reduction_alternative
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
      PrimitiveRemainingInfiniteMixedSourceRegime P sequence := by
  rcases primitive_selected_mixed_damped_fast_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | ⟨remaining, controls⟩
  · exact Or.inl hdone
  · rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | additiveA S C => exact (show False from remaining).elim
    | additiveB S C => exact Or.inr ⟨remaining, trivial⟩
    | layer S C => exact (show False from remaining).elim
    | stable S C => exact (show False from remaining).elim
    | mixed S C =>
        rcases controls with hlarge | ⟨L, hdata⟩
        · exact Or.inr ⟨remaining, hlarge⟩
        · obtain ⟨R, _, hsources, hregimes⟩ :=
            mixed_damped_finite_length_boundary_reduction C sequence admitted L ordinaryLimit hdata words
          exact Or.inl ⟨R, hsources, hregimes⟩

end Hilbert16.RawPackets
