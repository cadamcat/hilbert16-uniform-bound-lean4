import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Complete positive-slope undamped reductions from the actual composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- The finite ordinary-source-ordinary expression gives the complete
requested old jet rewriting. The same actual source keeps its independent
regime, and its literal middle clock diverges on the selected sequence.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_actual_positive_reduction
    (U : MixedUndampedPreparedSource C V limit r rates) (whole : U.WholeMiddle)
    (composition : U.OrdinaryFullComposition) (words : Finset (List (Fin a))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j) (kernelBoundaryGraphSequence B)) := by
  obtain ⟨Q,room,F,hconv,hl,hr,hopen,hanalytic,hi,hjets,tail⟩ := composition
  let point := fun n => sequence (V.subsequence (Q.subsequence n))
  let W := mixedUndampedImplicitRewriting C U Q.swapped F whole words
  have hbase (n : ℕ) : point n ∈ W.graph.base := tail n
  let z : ℕ → Space (a+W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a+W.extra) := mixedUndampedMiddleClockCoordinate (a := a) (S := S)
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
    alternative := Or.inr ⟨{coordinate := k,diverges := hdiv}⟩ }
  exact ⟨B,mixedUndampedSourceCalls_sources C U,
    mixedUndampedFullValueGraph_regimes C U Q.swapped F whole point tail room⟩

end Hilbert16.RawPackets
