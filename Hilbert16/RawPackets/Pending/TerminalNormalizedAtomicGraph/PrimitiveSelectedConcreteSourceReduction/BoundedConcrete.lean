import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveABoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.CallFreeConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableBoundedClockReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Bounded-clock reductions have no primitive call

Each bounded original clock extends by an ordinary analytic operation.
The resulting rewriting has no call, so the concrete-plan obligation is
vacuous. Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem layer_bounded_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : LayerSpec} (C : LayerCertificate K S)
    (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, hcount, _, hreg⟩ := layer_bounded_clock_source_reduction C working sequence admitted
    bounded words
  exact ⟨R, hcount, kernelBoundary_callFree_concretePlanSources hcount, hreg⟩

theorem stable_bounded_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : StableSpec} (C : StableCertificate K S)
    (working : (PrimitiveCertificate.stable S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, hcount, _, hreg⟩ := stable_bounded_clock_source_reduction C working sequence admitted
    bounded words
  exact ⟨R, hcount, kernelBoundary_callFree_concretePlanSources hcount, hreg⟩

theorem additiveA_bounded_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveASpec} (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).2.1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, hcount, _, hreg⟩ := additiveA_bounded_clock_source_reduction C working sequence admitted
    bounded words
  exact ⟨R, hcount, kernelBoundary_callFree_concretePlanSources hcount, hreg⟩

theorem additive_bounded_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (bounded : BddAbove (Set.range fun n => (C.layout (sequence n)).2.1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, hcount, _, hreg⟩ := additive_bounded_clock_source_reduction C working sequence admitted
    bounded words
  exact ⟨R, hcount, kernelBoundary_callFree_concretePlanSources hcount, hreg⟩

theorem mixed_bounded_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} (C : MixedCertificate K S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (boundedL : BddAbove (Set.range fun n => (C.layout (sequence n)).1))
    (boundedW : BddAbove (Set.range fun n => (C.layout (sequence n)).2.1))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, hcount, _, hreg⟩ := mixed_bounded_clock_source_reduction C working sequence admitted
    boundedL boundedW words
  exact ⟨R, hcount, kernelBoundary_callFree_concretePlanSources hcount, hreg⟩

end Hilbert16.RawPackets
