import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLargeClockAlternatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedFast
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedFinite
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite mixed length with a concrete residual plan

A finite mixed length is damped. The fast cut keeps the slow source plan,
and the one-call rewriting is the kernel reduction.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,973–1029,1085–1105;
11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixed_finite_length_forward_source_reduction {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks
      (sequence n)) atTop (𝓝 ordinaryLimit))
    (hdamp : S.damped = true) (L : ℝ)
    (hL : Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L))
    (hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, _, hsrc, hreg⟩ := mixed_damped_finite_length_reduction_with_librarySources
    (fun L => PrimitiveLibraryForwardPlanSources L) C sequence admitted L ordinaryLimit (mixed_damped_forward_fast_source C hdamp sequence admitted ordinaryLimit
      ordinaryConverges L hL hW) words
  exact ⟨R, hsrc, hreg⟩

/-- Project the concrete plan on the selected residual library. -/
theorem mixed_finite_length_concrete_source_reduction {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks
      (sequence n)) atTop (𝓝 ordinaryLimit))
    (hdamp : S.damped = true) (L : ℝ)
    (hL : Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L))
    (hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, forward, regimes⟩ := mixed_finite_length_forward_source_reduction C sequence admitted
    ordinaryLimit ordinaryConverges hdamp L hL hW words
  exact ⟨R, fun j => (forward j).concretePlans, regimes⟩

#print axioms mixed_finite_length_forward_source_reduction

end Hilbert16.RawPackets
