import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveBSelectedFiniteRatio
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteClockRatioProduct
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.BoundedConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.CallFreeConcrete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteFiniteRatio
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedRatioReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite clock ratios with concrete plan sources

A finite original ratio on the second additive model uses the actual
finite-ratio normalization, not an arbitrary cohort service. Bounded
clocks stay call-free. Source: 10-terminal.tex:517–555,846–945,973–1029;
11-counting.tex:724–789,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem primitive_selected_ratio_forwardPlan_alternative {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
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
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
      PrimitiveRemainingSelectedRegime P sequence := by
  rcases primitive_primary_clock_forwardPlan_alternative P sequence admitted limits words with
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
            obtain ⟨R, hcount, _, hreg⟩ := additive_bounded_clock_concretePlan_source_reduction C working
              sequence admitted hsecond.bddAbove_range words
            exact Or.inl ⟨R, kernelBoundary_callFree_forwardPlanSources hcount, hreg⟩
          · have haction := additiveB_selected_action_ratio_limit C sequence admitted r hratio
            exact Or.inl (additiveB_finite_ratio_forwardPlan_source_reduction C stateRoom working
              words sequence admitted hlarge (r - 1) haction)
        · exact Or.inr ⟨hratio, hremaining.2⟩

theorem primitive_selected_ratio_concretePlan_alternative {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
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
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
      PrimitiveRemainingSelectedRegime P sequence := by
  rcases primitive_selected_ratio_forwardPlan_alternative P sequence admitted limits ratioLimit words with ⟨R, hplan, hregime⟩ | remaining
  · exact Or.inl ⟨R, fun j => (hplan j).concretePlans, hregime⟩
  · exact Or.inr remaining

end Hilbert16.RawPackets
