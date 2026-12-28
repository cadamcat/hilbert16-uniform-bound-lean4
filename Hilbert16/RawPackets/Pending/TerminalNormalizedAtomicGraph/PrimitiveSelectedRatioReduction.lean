import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveBSelectedFiniteRatio
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteClockRatioProduct
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveOneRateReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual selected ratio regimes resolve the finite-ratio residual additive corner -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Only an additive or mixed large-clock corner remains. In the residual
additive family, every finite clock-ratio limit has already been reduced
on the actual old sequence, for finite or divergent inner clocks.
Source: 10-terminal.tex:517–555,846–945; 11-counting.tex:724–778. -/
def PrimitiveRemainingSelectedRegime {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  (match P.model with
    | .layer _ _ | .stable _ _ => False
    | .additiveB _ _ =>
        Tendsto (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop atTop
    | _ => True) ∧
    ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop

/-- Selected original clocks and ratios invoke the supplied finite-ratio
construction with the same actual certificate, state and working rooms.
The returned reductions retain their actual source libraries and call
regimes. No limiting ratio or source service is added at the terminal caller.
Source: 10-terminal.tex:517–555,846–945,973–1029;
11-counting.tex:724–789,838–871. -/
theorem primitive_selected_ratio_reduction_alternative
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
      PrimitiveRemainingSelectedRegime P sequence := by
  rcases primitive_primary_clock_reduction_alternative P sequence admitted limits words with
    hdone | hremaining
  · exact Or.inl hdone
  · rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | layer S C => exact (show False from hremaining.1).elim
    | stable S C => exact (show False from hremaining.1).elim
    | additiveA S C => exact Or.inr ⟨trivial, hremaining.2⟩
    | mixed S C => exact Or.inr ⟨trivial, hremaining.2⟩
    | additiveB S C =>
        rcases ratioLimit with ⟨r, hr, hratio⟩ | hratio
        · rcases limits 0 with ⟨q, hq, hfinite⟩ | hlarge
          · have hsecond := primitive_finite_ratio_second_clock_limit
              ⟨K, .additiveB S C, library, stateRoom, working⟩ sequence admitted q r hfinite hratio
            obtain ⟨R, _, hs, hreg⟩ := additive_bounded_clock_source_reduction C working
              sequence admitted hsecond.bddAbove_range words
            exact Or.inl ⟨R, hs, hreg⟩
          · exact Or.inl (additiveB_selected_finite_ratio_source_reduction finiteRatio C
              stateRoom working sequence admitted hlarge r hratio words)
        · exact Or.inr ⟨hratio, hremaining.2⟩

end Hilbert16.RawPackets
