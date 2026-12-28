import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFinalGraphClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFinalValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Complete zero-slope mixed reductions with every original independent jet -/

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

namespace MixedZeroSlopeSecondaryOperationData

/-- The actual seven-stage construction gives a complete finite
boundary reduction for every old jet request. One fixed tail keeps the
same three libraries, independent source regimes and divergent coordinate.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem zero_slope_actual_boundary_reduction (full : O.FullComposition) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j) (kernelBoundaryGraphSequence B)) := by
  let W := O.zeroSlopeImplicitRewriting full words
  obtain ⟨N,hN⟩ := eventually_atTop.mp (O.lastFiniteSourceDomain_actual full)
  let point := fun n => D.originalPoint (T.subsequence (O.subsequence (n+N)))
  have hbase (n : ℕ) : point n ∈ W.graph.base := hN (n+N) (Nat.le_add_left N n)
  let z : ℕ → Space (a+W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a+W.extra) := O.zeroSlopeMiddleClockCoordinate
  have hcoord (n : ℕ) : z n k =
      mixedReciprocalMiddleLength U.cut (C.layout (point n)).1 (C.layout (point n)).2.1 :=
    O.finalValueGraph_clock full (hbase n).1.1
  have hclock := ((U.middle_length_large.comp
    (D.selection.strictMono.comp (T.strictMono.comp O.strictMono)).tendsto_atTop).comp (tendsto_add_atTop_nat N))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => V.subsequence (D.selection.subsequence (T.subsequence (O.subsequence (n+N))))
    strictMono := V.strictMono.comp (D.selection.strictMono.comp (T.strictMono.comp
      (O.strictMono.comp (fun _ _ hij => Nat.add_lt_add_right hij N))))
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{coordinate := k,diverges := hdiv}⟩ }
  refine ⟨B,O.lastSourceGraph_sources,?_⟩
  intro j
  obtain ⟨room⟩ := O.lastSourceGraph_regimes full j
  exact ⟨terminalCallRegime_subsequence (O.lastSourceCalls j)
    (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))
    (fun n => n+N) (tendsto_add_atTop_nat N) room⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
