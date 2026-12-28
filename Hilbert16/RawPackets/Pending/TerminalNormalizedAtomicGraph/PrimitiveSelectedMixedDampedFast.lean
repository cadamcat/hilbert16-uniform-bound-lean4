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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLargeClockAlternatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedAdditiveACompleteReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual admitted fast cuts at the bounded-length mixed corner -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The mixed length either diverges or its actual finite limit produces
the same source-backed stable field and an admitted actual fast cut. -/
def PrimitiveMixedDampedFastControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (ordinaryLimit : Space a) : Prop :=
  match P.model with
  | .mixed _ C => Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∨
      ∃ L : ℝ, MixedDampedFastSourceData C sequence L ordinaryLimit
  | _ => True

/-- The original selected clocks and ordinary limit construct the bounded
length mixed forcing with its actual nonzero profile limits and source
library, then its actual admitted fast cut and independent chamber.
No new field, source, room or limiting tuple is assumed.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem primitive_selected_mixed_damped_fast_alternative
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
      (PrimitiveRemainingLargeSourceRegime P sequence ∧
        PrimitiveMixedDampedFastControls P sequence ordinaryLimit) := by
  rcases primitive_selected_additiveA_complete_reduction_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | remaining
  · exact Or.inl hdone
  · apply Or.inr
    refine ⟨remaining, ?_⟩
    rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | additiveA S C => exact (show False from remaining).elim
    | additiveB S C => trivial
    | layer S C => exact (show False from remaining).elim
    | stable S C => exact (show False from remaining).elim
    | mixed S C =>
        rcases mixed_selected_large_clock_alternatives C sequence admitted limits remaining with hlarge | ⟨hdamp, L, _, hL, hW⟩
        · exact Or.inl hlarge
        · exact Or.inr ⟨L, mixed_damped_original_fast_source C hdamp sequence admitted ordinaryLimit ordinaryConverges L hL hW⟩

end Hilbert16.RawPackets
