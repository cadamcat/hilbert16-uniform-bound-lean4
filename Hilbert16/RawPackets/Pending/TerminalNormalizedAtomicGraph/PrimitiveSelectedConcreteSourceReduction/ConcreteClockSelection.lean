import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.BoundedConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.CallFreeConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteStableReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Selected clocks with concrete plan sources

Bounded clocks give a call-free reduction. A divergent layer or stable
clock keeps the concrete plan on its one normalized call. Additive and
mixed models still report the divergent clock for the later regimes.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–789,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem primitive_bounded_clocks_concretePlan_source_reduction {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (bounded : ∀ i : Fin 2, BddAbove (Set.range fun q => P.model.clock i (sequence q)))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  rcases P with ⟨K, model, library, stateRoom, working⟩
  cases model with
  | additiveA S C =>
      exact additiveA_bounded_clock_concretePlan_source_reduction C working sequence admitted
        (bounded 1) words
  | additiveB S C =>
      exact additive_bounded_clock_concretePlan_source_reduction C working sequence admitted
        (bounded 1) words
  | layer S C =>
      exact layer_bounded_clock_concretePlan_source_reduction C working sequence admitted
        (bounded 0) words
  | stable S C =>
      exact stable_bounded_clock_concretePlan_source_reduction C working sequence admitted
        (bounded 0) words
  | mixed S C =>
      exact mixed_bounded_clock_concretePlan_source_reduction C working sequence admitted
        (bounded 0) (bounded 1) words

theorem primitive_primary_clock_forwardPlan_alternative {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun q => P.model.clock i (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
      ((match P.model with | .layer _ _ | .stable _ _ => False | _ => True) ∧
        ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop) := by
  rcases P with ⟨K, model, library, stateRoom, working⟩
  cases model with
  | layer S C =>
      rcases limits 0 with ⟨r, hr, hfinite⟩ | hlarge
      · obtain ⟨R, hcount, _, hreg⟩ := layer_bounded_clock_concretePlan_source_reduction C working
          sequence admitted hfinite.bddAbove_range words
        exact Or.inl ⟨R, kernelBoundary_callFree_forwardPlanSources hcount, hreg⟩
      · obtain ⟨R, _, hs, hreg⟩ := layer_large_clock_forwardPlan_source_reduction C working
          sequence admitted hlarge words
        exact Or.inl ⟨R, hs, hreg⟩
  | stable S C =>
      rcases limits 0 with ⟨r, hr, hfinite⟩ | hlarge
      · obtain ⟨R, hcount, _, hreg⟩ := stable_bounded_clock_concretePlan_source_reduction C working
          sequence admitted hfinite.bddAbove_range words
        exact Or.inl ⟨R, kernelBoundary_callFree_forwardPlanSources hcount, hreg⟩
      · obtain ⟨R, _, hs, hreg⟩ := stable_large_clock_forwardPlan_source_reduction C
          sequence admitted hlarge words
        exact Or.inl ⟨R, hs, hreg⟩
  | additiveA S C =>
      rcases primitive_primary_clock_boundary_alternative
        ⟨K, .additiveA S C, library, stateRoom, working⟩ sequence admitted limits words with
        ⟨R, hcount, _, hreg⟩ | hlarge
      · exact Or.inl ⟨R, kernelBoundary_callFree_forwardPlanSources hcount, hreg⟩
      · exact Or.inr ⟨trivial, hlarge⟩
  | additiveB S C =>
      rcases primitive_primary_clock_boundary_alternative
        ⟨K, .additiveB S C, library, stateRoom, working⟩ sequence admitted limits words with
        ⟨R, hcount, _, hreg⟩ | hlarge
      · exact Or.inl ⟨R, kernelBoundary_callFree_forwardPlanSources hcount, hreg⟩
      · exact Or.inr ⟨trivial, hlarge⟩
  | mixed S C =>
      rcases primitive_primary_clock_boundary_alternative
        ⟨K, .mixed S C, library, stateRoom, working⟩ sequence admitted limits words with
        ⟨R, hcount, _, hreg⟩ | hlarge
      · exact Or.inl ⟨R, kernelBoundary_callFree_forwardPlanSources hcount, hreg⟩
      · exact Or.inr ⟨trivial, hlarge⟩

theorem primitive_primary_clock_concretePlan_alternative {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun q => P.model.clock i (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
      ((match P.model with | .layer _ _ | .stable _ _ => False | _ => True) ∧
        ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop) := by
  rcases primitive_primary_clock_forwardPlan_alternative P sequence admitted limits words with
    ⟨R, forward, regimes⟩ | large
  · exact Or.inl ⟨R, fun j => (forward j).concretePlans, regimes⟩
  · exact Or.inr large

#print axioms primitive_primary_clock_forwardPlan_alternative

end Hilbert16.RawPackets
