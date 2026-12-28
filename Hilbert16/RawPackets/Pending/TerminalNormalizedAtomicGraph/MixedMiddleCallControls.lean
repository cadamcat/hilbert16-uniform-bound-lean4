import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleAnchorExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Same-source values and independent regimes on the actual middle call graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

theorem mixedMiddleCallGraph_base_of_actual (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedFirstTransferGraph C V.cut R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2)
    (hadmit : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain) :
    x ∈ (mixedMiddleCallGraph C V swapped R hzero).base := by
  refine ⟨hx,?_⟩
  change V.middleCall.arguments (fun j => (mixedMiddleCallExpressions C V.cut swapped R j).eval
    (Fin.append x ((mixedFirstTransferGraph C V.cut R hzero).branch x))) ∈ V.source.room.kernel.domain
  rw [mixedMiddleCallExpressions_eval,mixedMiddleAnchorExpressions_eval C V.cut V.cut_positive.le swapped R hzero hx hcut,
    V.middleCall_arguments]
  exact hadmit

theorem mixedMiddleCallGraph_branch_actual (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedFirstTransferGraph C V.cut R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedMiddleCallGraph C V swapped R hzero).branch x =
      Fin.append ((mixedFirstTransferGraph C V.cut R hzero).branch x)
        (mixedDampedMiddleAnchor C V.cut swapped x) := by
  rw [mixedMiddleCallGraph,terminalSourceArgumentGraph_branch]
  change Fin.append ((mixedFirstTransferGraph C V.cut R hzero).branch x)
    (fun j => (mixedMiddleCallExpressions C V.cut swapped R j).eval
      (Fin.append x ((mixedFirstTransferGraph C V.cut R hzero).branch x))) = _
  rw [mixedMiddleCallExpressions_eval,mixedMiddleAnchorExpressions_eval C V.cut V.cut_positive.le swapped R hzero hx hcut]

theorem mixedMiddleCallCalls_sources (R : KernelJetRewriting K words)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (mixedFirstTransferCalls R j).primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (mixedMiddleCallCalls C V R j).primitive.library :=
  terminalSourceArgumentGraph_sources (mixedFirstTransferCalls R) V.middleCall sources V.source.sources

/-- The full original middle anchor is the literal new coordinate block,
so the SAME independent chamber, auxiliary guard and canonical library
survive. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixedMiddleCallCalls_regimes (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (point : ℕ → Space a)
    (hbase : ∀ n, point n ∈ (mixedFirstTransferGraph C V.cut R hzero).base)
    (hcut : ∀ n, mixedReciprocalCut V.cut (C.layout (point n)).1 (C.layout (point n)).2.1 < 1/2)
    (old : ∀ j, Nonempty (TerminalCallSequenceRegime (mixedFirstTransferCalls R j)
      (fun n => Fin.append (point n) ((mixedFirstTransferGraph C V.cut R hzero).branch (point n)))))
    (room : Nonempty (LargeTerminalCallRoom V.middleCall
      (fun n => mixedDampedMiddleAnchor C V.cut swapped (point n)))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedMiddleCallCalls C V R j)
      (fun n => Fin.append (point n) ((mixedMiddleCallGraph C V swapped R hzero).branch (point n)))) := by
  apply terminalSourceArgumentGraph_regimes (mixedMiddleAdmittedGraph C V swapped R hzero)
    (mixedFirstTransferCalls R) V.middleCall (mixedMiddleCallExpressions C V.cut swapped R) _ _ point old
  have heq : (fun n j => (mixedMiddleCallExpressions C V.cut swapped R j).eval
      (Fin.append (point n) ((mixedMiddleAdmittedGraph C V swapped R hzero).branch (point n)))) =
        (fun n => mixedDampedMiddleAnchor C V.cut swapped (point n)) := by
    funext n
    rw [mixedMiddleCallExpressions_eval]
    exact mixedMiddleAnchorExpressions_eval C V.cut V.cut_positive.le swapped R hzero (hbase n) (hcut n)
  rw [heq]
  obtain ⟨room⟩ := room
  exact ⟨.large room⟩

def mixedMiddleCallValue (R : KernelJetRewriting K words) :=
  terminalAppendedSourceValue (mixedFirstTransferCalls R) V.middleCall

theorem mixedMiddleCallValue_regular (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)))}
    (hz : z ∈ (mixedMiddleCallGraph C V swapped R hzero).ambient) :
    (mixedMiddleCallValue C V R).RegularAt z :=
  (terminalAppendedSourceValue_regular _ _ _).mpr hz.2

/-- On the whole open old base, whenever the cut is inside the interval,
the middle output is the SAME actual source transfer. The assertion is
not restricted to the selected sequence. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
theorem mixedMiddleCallValue_eval (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleCallGraph C V swapped R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedMiddleCallValue C V R).eval (Fin.append x ((mixedMiddleCallGraph C V swapped R hzero).branch x)) =
      V.source.room.kernel.transfer (mixedDampedMiddleArguments (S := S) C V.cut x) := by
  rw [mixedMiddleCallValue,terminalAppendedSourceValue_eval,mixedMiddleCallGraph,
    terminalSourceArgumentGraph_branch,terminalExtensionNewProjection_append]
  change V.source.room.kernel.transfer (V.middleCall.arguments
    (fun j => (mixedMiddleCallExpressions C V.cut swapped R j).eval
      (Fin.append x ((mixedFirstTransferGraph C V.cut R hzero).branch x)))) = _
  rw [mixedMiddleCallExpressions_eval,
    mixedMiddleAnchorExpressions_eval C V.cut V.cut_positive.le swapped R hzero hx.1 hcut,V.middleCall_arguments]

end Hilbert16.RawPackets
