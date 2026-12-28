import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstArgumentGraph
/-! # Exact original reduction coordinates inside the first transfer-state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

/-- Every bounded derivative request includes its transfer value.
Source: 11-counting.tex:704–778. -/
theorem terminalWordsThrough_nil (a N : ℕ) : [] ∈ wordsThrough a N := by
  classical
  rw [wordsThrough,Finset.mem_biUnion]
  refine ⟨0,by simp,?_⟩
  exact Finset.mem_image.mpr ⟨(Fin.elim0 : Fin 0 → Fin a),Finset.mem_univ _,rfl⟩

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))}

/-- The complete original endpoint reduction tuple, including all its
auxiliary coordinates, is recovered by one literal linear projection.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem mixedFirstTransferGraph_inner (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {x : Space a} (hx : x ∈ (mixedFirstTransferGraph C A R hzero).base) :
    terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
      (terminalExtensionOldProjection a ((2+a)+R.extra) 1
        (Fin.append x ((mixedFirstTransferGraph C A R hzero).branch x))) =
      Fin.append (mixedDampedEndpointArguments C A true x)
        (R.graph.branch (mixedDampedEndpointArguments C A true x)) := by
  rw [mixedFirstTransferGraph,terminalExpressionGraphExtension_branch,
    terminalExtensionOldProjection_append,mixedFirstPullbackGraph,terminalImplicitGraphPullback_inner]
  rw [mixedFirstArgumentSlots_actual C A ((mixedFirstPullbackGraph_base C A R hzero x).mp hx).1]
  rfl

/-- On the original open interval-cut domain the new graph state is
exactly the original solution at the moving cut. Analytic dependence is
supplied by the complete endpoint reduction, not assumed for the old
solution as a function of moving time.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778. -/
theorem mixedFirstTransferGraph_cut_state (A : ℝ) (hA : 0 ≤ A)
    (R : KernelJetRewriting K words) (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedFirstTransferGraph C A R hzero).base)
    (hcut : mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1 < 1/2) :
    lastBlockCLM ((2+a)+R.extra) 1 ((mixedFirstTransferGraph C A R hzero).branch x) 0 =
      K.solution x (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) := by
  have hb := (mixedFirstPullbackGraph_base C A R hzero x).mp hx
  have had := (C.admitted x).mp hb.1
  let δ := mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds A _ _ hA had.1 had.2.1).1,by linarith only [hcut]⟩
  have hn : mixedDampedEndpointArguments C A true x ∈ K.domain := R.old_domain hb.2
  have ht := mixed_endpoint_transfer_identity C δ true x hb.1 hδ hn
  rw [mixedFirstTransferGraph_branch C A R hzero hx,terminal_lastBlock_append]
  exact ht.trans (congrArg (K.solution x) (mixedEndpointTime_endpoints δ).2.1)

end Hilbert16.RawPackets
