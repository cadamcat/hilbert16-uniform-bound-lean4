import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveABoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableBoundedClockReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite primary-clock reductions on original independent kernels -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Bounded primary clocks of an actual original primitive produce a
call-free regular graph for every requested old independent derivative.
Each of the five cases constructs its limiting analytic extension using
the original working-state margin. No sources on the old library are
assumed. Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789,838–871. -/
theorem primitive_bounded_primary_clocks_source_reduction {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (bounded : ∀ i : Fin 2, BddAbove (Set.range fun q => P.model.clock i (sequence q)))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  rcases P with ⟨K, model, library, stateRoom, working⟩
  cases model with
  | additiveA S C =>
      exact additiveA_bounded_clock_source_reduction C working sequence admitted (bounded 1) words
  | additiveB S C =>
      exact additive_bounded_clock_source_reduction C working sequence admitted (bounded 1) words
  | layer S C =>
      exact layer_bounded_clock_source_reduction C working sequence admitted (bounded 0) words
  | stable S C =>
      exact stable_bounded_clock_source_reduction C working sequence admitted (bounded 0) words
  | mixed S C =>
      exact mixed_bounded_clock_source_reduction C working sequence admitted (bounded 0) (bounded 1) words

/-- The selected actual clock limits either construct the complete
call-free finite reduction or exhibit an actual divergent primary clock.
The finite branch has no extension or source service premise.
Source: 11-counting.tex:724–789,838–871; 10-terminal.tex:973–1029. -/
theorem primitive_primary_clock_boundary_alternative {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun q => P.model.clock i (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop := by
  rcases limits 0 with ⟨r, hr, hzero⟩ | hzero
  · rcases limits 1 with ⟨s, hs, hone⟩ | hone
    · apply Or.inl
      apply primitive_bounded_primary_clocks_source_reduction P sequence admitted _ words
      intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact hzero.bddAbove_range
      · exact hone.bddAbove_range
    · exact Or.inr ⟨1, hone⟩
  · exact Or.inr ⟨0, hzero⟩

end Hilbert16.RawPackets
