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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeWholeFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundedWReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # An independent divergent shifted-clock call at the original terminal inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def PrimitiveMixedBoundaryLargeCallControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  match P.model with
  | .mixed _ C => ∃ D : MixedBoundaryClockData C sequence,
      Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop atTop ∧
        ∃ F : MixedBoundaryLargeSource D limit, F.WholeMiddle ∧ F.MiddleCallRoom
  | _ => True

/-- Original terminal inputs supply an independent room and an actual
normalized auxiliary graph for the SAME divergent shifted-clock source.
Its WHOLE old middle identity and canonical library are retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem primitive_selected_mixed_boundary_large_call_alternative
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
    (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      (PrimitiveRemainingBothLargeSourceRegime P sequence ∧
        PrimitiveMixedBoundaryLargeCallControls P sequence ordinaryLimit) := by
  rcases primitive_selected_mixed_boundary_large_source_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words hzero with hdone | hr
  · exact Or.inl hdone
  · rcases P with ⟨K,model,library,stateRoom,working⟩
    cases model with
    | additiveA S C => exact Or.inr ⟨hr.1,trivial⟩
    | additiveB S C => exact Or.inr ⟨hr.1,trivial⟩
    | layer S C => exact Or.inr ⟨hr.1,trivial⟩
    | stable S C => exact Or.inr ⟨hr.1,trivial⟩
    | mixed S C =>
        obtain ⟨D,hlargeW,F,hwhole⟩ := hr.2
        exact Or.inr ⟨hr.1,D,hlargeW,F,hwhole,F.actual_middle_call_room admitted⟩

end Hilbert16.RawPackets
