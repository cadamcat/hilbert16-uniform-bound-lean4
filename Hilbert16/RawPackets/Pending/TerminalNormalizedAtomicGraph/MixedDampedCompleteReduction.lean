import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedImplicitRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedLastTransferGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFullMiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Complete damped mixed reductions with all original independent jets -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

/-- The actual three-piece construction gives a complete original
kernel reduction, including all requested old jets. Its literal middle
clock diverges on the same selected sequence, and every source library
and independent chamber is retained. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_boundary_reduction
    (V : MixedDampedPreparedSource C sequence limit) (words : Finset (List (Fin a)))
    (hzero : [] ∈ words) (graphs : V.LastTransferGraphs words hzero) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j) (kernelBoundaryGraphSequence B)) := by
  obtain ⟨Q,σ,hσ,R,aligned,sources,regimes,room,firstSources,firstRegimes,
    middleSources,middleRegimes,lastSources,lastRegimes,tail⟩ := graphs
  let point := fun n => sequence (Q.subsequence (σ n))
  let W := mixedDampedImplicitRewriting C V Q.swapped (R true).rewriting (R false).rewriting hzero
  have hbase (n : ℕ) : point n ∈ W.graph.base := (tail n).2.2.2.2.2.2.1
  let z : ℕ → Space (a+W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a+W.extra) := mixedFullMiddleAnchorEmbedding a S
    (R true).rewriting.extra (R false).rewriting.extra ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))
  have hcoord (n : ℕ) : z n k =
      mixedReciprocalMiddleLength V.cut (C.layout (point n)).1 (C.layout (point n)).2.1 :=
    mixedFullMiddleAnchor_clock C V Q.swapped (R true).rewriting (R false).rewriting hzero (hbase n)
  have hclock := V.middle_length_large.comp (Q.strictMono.comp hσ).tendsto_atTop
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := Q.subsequence ∘ σ
    strictMono := Q.strictMono.comp hσ
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k,diverges := hdiv }⟩ }
  exact ⟨B,lastSources,lastRegimes⟩

end Hilbert16.RawPackets
