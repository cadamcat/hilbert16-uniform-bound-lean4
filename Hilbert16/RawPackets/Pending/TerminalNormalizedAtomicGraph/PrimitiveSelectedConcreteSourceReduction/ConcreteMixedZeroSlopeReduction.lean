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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFinalGraphClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFinalValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Zero-slope boundary reduction with concrete endpoint plans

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
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

private theorem zeroSlope_lastSourceCalls_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source U.source.library)
    (hsrc : ∀ left, source (D.source left).library) :
    ∀ j, source (O.lastSourceCalls j).primitive.library := by
  have hfirst := terminalAppendedCallFamily_librarySources source
    (Fin.elim0 : Fin 0 → PrimitiveCall (a + (2 + a))) (D.source true).call
    (fun j => j.elim0) (hsrc true)
  have hstate : ∀ j, source
      (O.firstEndpointStateCalls j).primitive.library :=
    fun j => hfirst j
  have hcentral := terminalAppendedCallFamily_librarySources source O.firstEndpointStateCalls U.middleCall hstate hQ
  have hlastEnd : ∀ j, source
      (O.lastEndpointCalls j).primitive.library :=
    fun j => hcentral j
  exact terminalAppendedCallFamily_librarySources source O.lastEndpointCalls (D.source false).call hlastEnd (hsrc false)

theorem zeroSlope_lastSourceCalls_concrete
    (hQ : PrimitiveLibraryConcretePlanSources U.source.library)
    (hsrc : ∀ left, PrimitiveLibraryConcretePlanSources (D.source left).library) :
    ∀ j, PrimitiveLibraryConcretePlanSources (O.lastSourceCalls j).primitive.library :=
  zeroSlope_lastSourceCalls_librarySources O (fun L => PrimitiveLibraryConcretePlanSources L) hQ hsrc

theorem zero_slope_boundary_reduction_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source U.source.library)
    (hsrc : ∀ left, source (D.source left).library)
    (full : O.FullComposition) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, source (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  let W := O.zeroSlopeImplicitRewriting full words
  obtain ⟨N, hN⟩ := eventually_atTop.mp (O.lastFiniteSourceDomain_actual full)
  let point := fun n => D.originalPoint (T.subsequence (O.subsequence (n + N)))
  have hbase (n : ℕ) : point n ∈ W.graph.base := hN (n + N) (Nat.le_add_left N n)
  let z : ℕ → Space (a + W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a + W.extra) := O.zeroSlopeMiddleClockCoordinate
  have hcoord (n : ℕ) : z n k =
      mixedReciprocalMiddleLength U.cut (C.layout (point n)).1 (C.layout (point n)).2.1 :=
    O.finalValueGraph_clock full (hbase n).1.1
  have hclock := ((U.middle_length_large.comp
    (D.selection.strictMono.comp (T.strictMono.comp O.strictMono)).tendsto_atTop).comp
      (tendsto_add_atTop_nat N))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => V.subsequence (D.selection.subsequence
      (T.subsequence (O.subsequence (n + N))))
    strictMono := V.strictMono.comp (D.selection.strictMono.comp (T.strictMono.comp
      (O.strictMono.comp (fun _ _ hij => Nat.add_lt_add_right hij N))))
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  refine ⟨B, zeroSlope_lastSourceCalls_librarySources O source hQ hsrc, ?_⟩
  intro j
  obtain ⟨room⟩ := O.lastSourceGraph_regimes full j
  exact ⟨terminalCallRegime_subsequence (O.lastSourceCalls j)
    (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))
    (fun n => n + N) (tendsto_add_atTop_nat N) room⟩

theorem zero_slope_boundary_reduction_concrete
    (hQ : PrimitiveLibraryConcretePlanSources U.source.library)
    (hsrc : ∀ left, PrimitiveLibraryConcretePlanSources (D.source left).library)
    (full : O.FullComposition) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) :=
  zero_slope_boundary_reduction_with_librarySources O
    (fun L => PrimitiveLibraryConcretePlanSources L) hQ hsrc full words

end Hilbert16.RawPackets
