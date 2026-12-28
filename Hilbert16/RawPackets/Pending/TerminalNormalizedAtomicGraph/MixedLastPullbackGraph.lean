import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # The same last endpoint reduction on the actual independent argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

def mixedLastPullbackGraph (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalImplicitGraphPullback (mixedLastArgumentGraph C V swapped Rfirst hzero)
    (terminalKernelRewritingValueGraph Rlast hzero)
    (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra))

theorem mixedLastPullbackGraph_base (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) (x : Space a)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    x ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).base ↔
      x ∈ (mixedMiddleTransferGraph C V swapped Rfirst hzero).base ∧
        mixedDampedEndpointArguments C V.cut false x ∈ Rlast.graph.base := by
  change (x ∈ (mixedMiddleTransferGraph C V swapped Rfirst hzero).base ∧
    terminalGraphArguments (mixedLastArgumentGraph C V swapped Rfirst hzero)
      (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra)) x ∈ Rlast.graph.base) ↔ _
  constructor
  · rintro ⟨hx,ha⟩
    exact ⟨hx,by rwa [mixedLastArgumentSlots_actual C V swapped Rfirst hzero hx hcut] at ha⟩
  · rintro ⟨hx,ha⟩
    exact ⟨hx,by rwa [mixedLastArgumentSlots_actual C V swapped Rfirst hzero hx hcut]⟩

def mixedLastPullbackCalls (Rfirst Rlast : KernelJetRewriting K words) :=
  terminalImplicitCallFamily (mixedLastArgumentCalls C V Rfirst) Rlast.call
    (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra)

def mixedLastPullbackEquations (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalImplicitEquationExpressions (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra)
    (mixedLastArgumentEquations C V swapped Rfirst hzero) Rlast.graph_expression

theorem mixedLastPullbackEquations_finite (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+(MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra))}
    (hz : z ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).ambient) :
    ∀ j, (mixedLastPullbackEquations C V swapped Rfirst Rlast hzero j).RegularAt z ∧
      (mixedLastPullbackEquations C V swapped Rfirst Rlast hzero j).eval z =
        (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).equation z j :=
  terminalImplicitEquationExpressions_finite (mixedLastArgumentGraph C V swapped Rfirst hzero)
    (terminalKernelRewritingValueGraph Rlast hzero)
    (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra)
    (mixedLastArgumentEquations C V swapped Rfirst hzero) Rlast.graph_expression
    (fun _ hy => mixedLastArgumentEquations_finite C V swapped Rfirst hzero hy)
    (fun _ hy => terminalKernelRewritingValueGraph_finite Rlast hzero hy) hz

theorem mixedLastPullbackCalls_admitted (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+(MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra))}
    (hz : z ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).ambient) :
    ∀ j, (mixedLastPullbackCalls C V Rfirst Rlast j).arguments z ∈
      (mixedLastPullbackCalls C V Rfirst Rlast j).primitive.kernel.domain :=
  terminalImplicitCallFamily_admitted (mixedLastArgumentGraph C V swapped Rfirst hzero)
    (terminalKernelRewritingValueGraph Rlast hzero) (mixedLastArgumentCalls C V Rfirst) Rlast.call
    (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra)
    (fun _ hy => mixedLastArgumentCalls_admitted C V swapped Rfirst hzero hy)
    (fun _ hy => terminalKernelRewritingValueGraph_calls Rlast hzero hy) hz

def mixedLastPullbackValue (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalImplicitInnerExpression (mixedLastArgumentCalls C V Rfirst)
    (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra) (Rlast.expression [] hzero)

theorem mixedLastPullbackValue_regular (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+(MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra))}
    (hz : z ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).ambient) :
    (mixedLastPullbackValue C V Rfirst Rlast hzero).RegularAt z :=
  (terminalImplicitInnerExpression_regular _ _ _ z).mpr
    (terminalKernelRewritingValueGraph_value_regular Rlast hzero hz.2)

/-- The SAME last reduction is pulled back through its actual argument
slots. Its transfer identity holds on the whole sequential open base
with an interior cut. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedLastPullbackValue_eval (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedLastPullbackValue C V Rfirst Rlast hzero).eval
      (Fin.append x ((mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).branch x)) =
        K.transfer (mixedDampedEndpointArguments C V.cut false x) := by
  rw [mixedLastPullbackValue,terminalImplicitInnerExpression_eval,mixedLastPullbackGraph,
    terminalImplicitGraphPullback_inner]
  have hbase : terminalGraphArguments (mixedLastArgumentGraph C V swapped Rfirst hzero)
      (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra)) x ∈ Rlast.graph.base := hx.2
  change (Rlast.expression [] hzero).eval (Fin.append _ (Rlast.graph.branch _)) = _
  rw [← Rlast.identity _ hbase [] hzero,mixedLastArgumentSlots_actual C V swapped Rfirst hzero hx.1 hcut]
  rfl

end Hilbert16.RawPackets
