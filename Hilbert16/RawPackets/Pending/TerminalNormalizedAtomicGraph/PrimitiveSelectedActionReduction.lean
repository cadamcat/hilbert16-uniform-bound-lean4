import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveABoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteClockRatioProduct
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedRatioReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original selected ratios resolve both finite-ratio additive families -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Both additive families retain only their infinite clock-ratio corners;
the mixed family retains its selected divergent primary clocks. -/
def PrimitiveRemainingActionRegime {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  (match P.model with
    | .layer _ _ | .stable _ _ => False
    | .additiveA _ _ | .additiveB _ _ =>
        Tendsto (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop atTop
    | .mixed _ _ => True) ∧
    ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop

/-- Actual original admission and the jointly selected ratios construct
complete reductions for BOTH finite-ratio additive corners. Their new
independent chambers and libraries belong to the SAME constructed sources.
No ordinary limit, normalized flow or source service is added to the caller.
Source: 10-terminal.tex:333–347,517–555,846–945,973–1029;
11-counting.tex:724–789,838–871. -/
theorem primitive_selected_action_reduction_alternative
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun q => P.model.clock i (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop))
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop atTop))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      PrimitiveRemainingActionRegime P sequence := by
  rcases primitive_selected_ratio_reduction_alternative finiteRatio P sequence admitted limits ratioLimit words with
    hdone | hremaining
  · exact Or.inl hdone
  · rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | layer S C => exact (show False from hremaining.1).elim
    | stable S C => exact (show False from hremaining.1).elim
    | mixed S C => exact Or.inr ⟨trivial, hremaining.2⟩
    | additiveB S C => exact Or.inr ⟨hremaining.1, hremaining.2⟩
    | additiveA S C =>
        rcases ratioLimit with ⟨r, _, hratio⟩ | hratio
        · rcases limits 0 with ⟨q, _, hfinite⟩ | hlarge
          · have hsecond := primitive_finite_ratio_second_clock_limit
              ⟨K, .additiveA S C, library, stateRoom, working⟩ sequence admitted q r hfinite hratio
            obtain ⟨R, _, hs, hreg⟩ := additiveA_bounded_clock_source_reduction C working
              sequence admitted hsecond.bddAbove_range words
            exact Or.inl ⟨R, hs, hreg⟩
          · obtain ⟨R, _, hs, hreg⟩ := additiveA_finite_ratio_source_reduction C working
              sequence admitted hlarge r hratio words
            exact Or.inl ⟨R, hs, hreg⟩
        · exact Or.inr ⟨hratio, hremaining.2⟩

end Hilbert16.RawPackets
