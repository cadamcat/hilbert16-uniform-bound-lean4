import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLargeClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableLargeClockReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original clock selection resolves both one-rate primitive families -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- For actual selected clock limits, stable and layer primitives have
complete source-backed boundary reductions. The remaining large-clock
alternative belongs only to the additive or mixed primitive families.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem primitive_primary_clock_reduction_alternative {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun q => P.model.clock i (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      ((match P.model with | .layer _ _ | .stable _ _ => False | _ => True) ∧
        ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop) := by
  rcases P with ⟨K, model, library, stateRoom, working⟩
  cases model with
  | layer S C =>
      rcases limits 0 with ⟨r, hr, hfinite⟩ | hlarge
      · obtain ⟨R, _, hs, hreg⟩ := layer_bounded_clock_source_reduction C working
          sequence admitted hfinite.bddAbove_range words
        exact Or.inl ⟨R, hs, hreg⟩
      · obtain ⟨R, _, hs, hreg⟩ := layer_large_clock_source_reduction C working
          sequence admitted hlarge words
        exact Or.inl ⟨R, hs, hreg⟩
  | stable S C =>
      rcases limits 0 with ⟨r, hr, hfinite⟩ | hlarge
      · obtain ⟨R, _, hs, hreg⟩ := stable_bounded_clock_source_reduction C working
          sequence admitted hfinite.bddAbove_range words
        exact Or.inl ⟨R, hs, hreg⟩
      · obtain ⟨R, _, hs, hreg⟩ := stable_large_clock_source_reduction C
          sequence admitted hlarge words
        exact Or.inl ⟨R, hs, hreg⟩
  | additiveA S C =>
      rcases primitive_primary_clock_boundary_alternative
        ⟨K, .additiveA S C, library, stateRoom, working⟩ sequence admitted limits words with
        ⟨R, _, hs, hreg⟩ | hlarge
      · exact Or.inl ⟨R, hs, hreg⟩
      · exact Or.inr ⟨trivial, hlarge⟩
  | additiveB S C =>
      rcases primitive_primary_clock_boundary_alternative
        ⟨K, .additiveB S C, library, stateRoom, working⟩ sequence admitted limits words with
        ⟨R, _, hs, hreg⟩ | hlarge
      · exact Or.inl ⟨R, hs, hreg⟩
      · exact Or.inr ⟨trivial, hlarge⟩
  | mixed S C =>
      rcases primitive_primary_clock_boundary_alternative
        ⟨K, .mixed S C, library, stateRoom, working⟩ sequence admitted limits words with
        ⟨R, _, hs, hreg⟩ | hlarge
      · exact Or.inl ⟨R, hs, hreg⟩
      · exact Or.inr ⟨trivial, hlarge⟩

end Hilbert16.RawPackets
