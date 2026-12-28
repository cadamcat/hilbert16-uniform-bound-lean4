import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFinalGraphClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFinalValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Divergent boundary reduction with concrete source plans

The last source family is the true endpoint source, the prepared middle
call, and the false endpoint source. Each keeps its concrete plan.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit} {T : MixedBoundaryLargeEndpointData F}
  {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B)

private theorem boundaryLarge_lastSourceCalls_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source F.source.library)
    (hsrc : ∀ left, source (T.source left).library) :
    ∀ j, source (O.lastSourceCalls j).primitive.library := by
  have hfirst := terminalAppendedCallFamily_librarySources source
    (Fin.elim0 : Fin 0 → PrimitiveCall (a + (2 + MixedOriginalArity D.spec))) (T.source true).call
    (fun j => j.elim0)
    (hsrc true)
  have hstate : ∀ j, source
      (O.firstEndpointStateCalls j).primitive.library :=
    fun j => hfirst j
  have hcentral := terminalAppendedCallFamily_librarySources source O.firstEndpointStateCalls F.middleCall hstate hQ
  have hlastEnd : ∀ j, source
      (O.lastEndpointCalls j).primitive.library :=
    fun j => hcentral j
  exact terminalAppendedCallFamily_librarySources source O.lastEndpointCalls (T.source false).call hlastEnd (hsrc false)

theorem boundaryLarge_lastSourceCalls_concrete
    (hQ : PrimitiveLibraryConcretePlanSources F.source.library)
    (hsrc : ∀ left, PrimitiveLibraryConcretePlanSources (T.source left).library) :
    ∀ j, PrimitiveLibraryConcretePlanSources (O.lastSourceCalls j).primitive.library :=
  boundaryLarge_lastSourceCalls_librarySources O
    (fun L => PrimitiveLibraryConcretePlanSources L) hQ hsrc

theorem boundary_large_boundary_reduction_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source F.source.library)
    (hsrc : ∀ left, source (T.source left).library)
    (full : O.FullComposition) (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, source (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  let W := O.boundaryLargeImplicitRewriting full words
  obtain ⟨N, hN⟩ := eventually_atTop.mp (O.lastFiniteSourceDomain_actual full)
  let point := fun n => T.originalPoint (B.subsequence (O.subsequence (n + N)))
  have hbase (n : ℕ) : point n ∈ W.graph.base := hN (n + N) (Nat.le_add_left N n)
  let z : ℕ → Space (a + W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a + W.extra) := O.boundaryLargeMiddleClockCoordinate
  have hcoord (n : ℕ) : z n k =
      mixedReciprocalMiddleLength F.cut (D.arguments (point n)).1 (D.arguments (point n)).2.1 :=
    O.finalValueGraph_clock full (hbase n).1.1
  have hclock := (F.middle_length_large.comp
    (T.selection.strictMono.comp (B.strictMono.comp O.strictMono)).tendsto_atTop).comp
      (tendsto_add_atTop_nat N)
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => F.index (T.selection.subsequence (B.subsequence (O.subsequence (n + N))))
    strictMono := F.index_strictMono.comp (T.selection.strictMono.comp (B.strictMono.comp
      (O.strictMono.comp (fun _ _ hij => Nat.add_lt_add_right hij N))))
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  refine ⟨R, boundaryLarge_lastSourceCalls_librarySources O source hQ hsrc, ?_⟩
  intro j
  obtain ⟨room⟩ := O.lastSourceGraph_regimes full j
  exact ⟨terminalCallRegime_subsequence (O.lastSourceCalls j)
    (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))
    (fun n => n + N) (tendsto_add_atTop_nat N) room⟩

theorem boundary_large_boundary_reduction_concrete
    (hQ : PrimitiveLibraryConcretePlanSources F.source.library)
    (hsrc : ∀ left, PrimitiveLibraryConcretePlanSources (T.source left).library)
    (full : O.FullComposition) (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) :=
  boundary_large_boundary_reduction_with_librarySources O
    (fun L => PrimitiveLibraryConcretePlanSources L) hQ hsrc full words

end Hilbert16.RawPackets
