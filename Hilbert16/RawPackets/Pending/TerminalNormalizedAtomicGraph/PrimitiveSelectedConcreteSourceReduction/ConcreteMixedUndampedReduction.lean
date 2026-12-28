import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedFullGraphControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedFullValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPositiveReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Undamped positive-slope reduction with a concrete source plan

The full graph appends the prepared middle call to an empty family. That
call's library is the prepared source, so its concrete plan is the plan
of every rewriting call.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

theorem mixedUndampedSourceCalls_concrete
    (hQ : PrimitiveLibraryConcretePlanSources U.source.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedUndampedSourceCalls C U j).primitive.library :=
  concretePlan_appendedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + 2)) U.middleCall
    (empty_earlier_plan _) hQ

private theorem mixed_undamped_positive_reduction_with_librarySources
    (source : ∀ {d : ℕ} {J : ScalarKernel d} {M : PrimitiveCertificate J},
      RetestablePrimitiveLibrary M → Prop)
    (sources : ∀ j, source (mixedUndampedSourceCalls C U j).primitive.library)
    (whole : U.WholeMiddle) (composition : U.OrdinaryFullComposition)
    (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, source (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  obtain ⟨Q, room, F, _, _, _, _, _, _, _, tail⟩ := composition
  let point := fun n => sequence (V.subsequence (Q.subsequence n))
  let W := mixedUndampedImplicitRewriting C U Q.swapped F whole words
  have hbase (n : ℕ) : point n ∈ W.graph.base := tail n
  let z : ℕ → Space (a + W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a + W.extra) := mixedUndampedMiddleClockCoordinate (a := a) (S := S)
  have hcoord (n : ℕ) : z n k =
      mixedReciprocalMiddleLength U.cut (C.layout (point n)).1 (C.layout (point n)).2.1 :=
    mixedUndampedFullValueGraph_clock C U Q.swapped F whole (tail n)
  have hclock := U.middle_length_large.comp Q.strictMono.tendsto_atTop
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := V.subsequence ∘ Q.subsequence
    strictMono := V.strictMono.comp Q.strictMono
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  exact ⟨B, sources,
    mixedUndampedFullValueGraph_regimes C U Q.swapped F whole point tail room⟩

theorem mixed_undamped_positive_reduction_concrete
    (hQ : PrimitiveLibraryConcretePlanSources U.source.library)
    (whole : U.WholeMiddle) (composition : U.OrdinaryFullComposition)
    (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) :=
  mixed_undamped_positive_reduction_with_librarySources C U
    (fun L => PrimitiveLibraryConcretePlanSources L) (mixedUndampedSourceCalls_concrete C U hQ)
    whole composition words

/-- The positive-slope rewriting keeps the prepared library on its middle call.
Source: 10-terminal.tex:973–1029. -/
theorem mixed_undamped_positive_reduction_forwardPlan
    (hQ : PrimitiveLibraryForwardPlanSources U.source.library)
    (whole : U.WholeMiddle) (composition : U.OrdinaryFullComposition)
    (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  apply mixed_undamped_positive_reduction_with_librarySources C U
    (fun L => PrimitiveLibraryForwardPlanSources L) _ whole composition words
  intro j
  refine Fin.addCases (fun i => i.elim0) (fun i => ?_) j
  change PrimitiveLibraryForwardPlanSources
    (terminalAppendedCallFamily (Fin.elim0 : Fin 0 → PrimitiveCall (a + 2))
      U.middleCall (i.natAdd 0)).primitive.library
  rw [terminalAppendedCallFamily_new]
  exact hQ

#print axioms mixed_undamped_positive_reduction_forwardPlan

end Hilbert16.RawPackets
