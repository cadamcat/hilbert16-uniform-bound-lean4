import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioSuppliers
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLargeClockAlternatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteLastReady
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBFiniteInner
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBLargeInner
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteInfiniteRatio
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryLarge
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedBoundaryLargeEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedBoth
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedFiniteLength
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedIntegerReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedUndampedBoth
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointComplete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointInitial
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointNormalized
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedEndpointSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedInfiniteRatioReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleChamber
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMiddleStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Every divergent mixed regime keeps forward plans on its actual chosen rewriting
libraries. The finite and divergent shifted clocks retain the integer and mixed
middle sources at the corresponding original limits.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_selected_large_clock_forward_reduction
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (library : RetestablePrimitiveLibrary (.mixed S C)) (stateRoom : UniformKernelStateRoom K)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (limits : ∀ i : Fin 2,
      (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => (PrimitiveCertificate.mixed S C).clock i (sequence n)) atTop (𝓝 r)) ∨
      Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock i (sequence n)) atTop atTop)
    (large : ∃ i : Fin 2,
      Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock i (sequence n)) atTop atTop)
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => (PrimitiveCertificate.mixed S C).clock 1 (sequence n) /
          (PrimitiveCertificate.mixed S C).clock 0 (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock 1 (sequence n) /
          (PrimitiveCertificate.mixed S C).clock 0 (sequence n)) atTop atTop))
    (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 ordinaryLimit))
    (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  rcases mixed_selected_large_clock_alternatives C sequence admitted limits large with
    hlen | ⟨hdamp, _L, _, hL, hW⟩
  · have hWlim :
        (∃ W : ℝ, 0 ≤ W ∧ Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) ∨
          Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop := by
      simpa [PrimitiveCertificate.clock] using limits 1
    rcases hWlim with ⟨W, _, hW⟩ | hW
    · exact mixed_finite_second_clock_forward_reduction (C := C) (sequence := sequence)
        working admitted ordinaryLimit ordinaryConverges hlen W hW words
    · cases hdamp : S.damped with
      | true =>
          exact mixed_damped_both_large_forwardPlan_reduction
            ⟨K, .mixed S C, library, stateRoom, working⟩ C rfl working sequence admitted
            ordinaryLimit ordinaryConverges hlen hW ratioLimit hdamp words hzero
      | false =>
          rcases mixed_undamped_both_large_forward_reduction
              ⟨K, .mixed S C, library, stateRoom, working⟩ C rfl working sequence admitted
              ordinaryLimit ordinaryConverges hlen hW ratioLimit hdamp words with
            hred | boundary
          · exact hred
          · rcases mixed_boundary_finite_from_positive_forward C sequence admitted working
              ordinaryLimit ordinaryConverges hlen boundary words with
              hred | ⟨D, hlargeW⟩
            · exact hred
            · obtain ⟨F, hQ⟩ := mixed_boundary_large_source_forward D admitted
                working ordinaryLimit ordinaryConverges hlen hlargeW
              exact boundary_large_forward_reduction_from_source F hQ admitted working words
  · exact mixed_finite_length_forward_source_reduction C sequence admitted ordinaryLimit
      ordinaryConverges hdamp _L hL hW words

/-- The actual primitive selection retains concrete plan provenance on
its same rewriting libraries, together with all original finite jets and
independent normalized regimes. Each actual chart and word still has its
own original dispersal and smaller request room; no common analytic radius
or order-independent start is asserted.
Source: 04-calculus.tex:95–158,245–313; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871.

Retain the canonical plan sources before projecting to cohort sources in
the existing primitive reductions. Transport them through their unchanged
call renamings and exact graph compositions. Use the actual finite-ratio
factory, rather than an arbitrary service with only cohort provenance. -/
theorem primitive_selected_complete_forward_source_reduction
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
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  rcases primitive_selected_infinite_ratio_forwardPlan_alternative P sequence admitted limits
      ratioLimit words with done | rem
  · exact done
  · rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | layer S C => exact False.elim rem
    | stable S C => exact False.elim rem
    | additiveB S C =>
        have largeRatio := rem.1
        rcases rem.2.1 with innerLarge | ⟨r, hr, converges⟩
        · exact additiveB_infinite_ratio_large_inner_forwardPlan_source_reduction C stateRoom working
            words sequence admitted innerLarge largeRatio
        · exact additiveB_infinite_ratio_finite_inner_forwardPlan_source_reduction C stateRoom working
            words sequence admitted r hr converges largeRatio
    | additiveA S C =>
        obtain ⟨_, _, pieces, hfinite, hlarge, hfiniteFirst, hfiniteLarge⟩ :=
          additiveA_remaining_forward_finite_last_ready C working
          sequence admitted ordinaryConverges rem.1 rem.2.1
          (additiveA_remaining_outer_diverges C sequence rem.2.2.1) words
        cases hfirst : pieces (additiveAFirstEndpoint S) with
        | large center b B Qr D op =>
            cases hlast : pieces (!additiveAFirstEndpoint S) with
            | finite _ => exact hfinite hfirst hlast
            | large centerL bL BL QrL DL opL => exact hlarge hfirst hlast
        | finite op =>
            cases hlast : pieces (!additiveAFirstEndpoint S) with
            | finite opL => exact hfiniteFirst hfirst hlast
            | large centerL bL BL QrL DL opL => exact hfiniteLarge hfirst hlast
    | mixed S C =>
        exact mixed_selected_large_clock_forward_reduction C library stateRoom working sequence
          admitted limits rem ratioLimit ordinaryLimit ordinaryConverges words hzero

theorem primitive_selected_complete_concrete_source_reduction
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
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, sources, regimes⟩ := primitive_selected_complete_forward_source_reduction
    P sequence admitted limits ratioLimit ordinaryLimit ordinaryConverges words hzero
  exact ⟨R, fun j => (sources j).concretePlans, regimes⟩

#print axioms primitive_selected_complete_forward_source_reduction

#print axioms mixed_selected_large_clock_forward_reduction

end Hilbert16.RawPackets
