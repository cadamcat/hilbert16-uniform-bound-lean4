import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdmittedSourceBase
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleAnchorExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
/-! # The actual mixed middle call on one finite regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))}

def mixedMiddleCallExpressions (A : ℝ) (swapped : Bool) (R : KernelJetRewriting K words) :
    Fin ((a+1)+MixedOriginalArity S) → TerminalExpression (mixedFirstTransferCalls R) :=
  fun j => liftCallFreeTerminal (mixedFirstTransferCalls R) (Function.Embedding.refl _)
    (mixedMiddleAnchorExpressions C A swapped R j)

theorem mixedMiddleCallExpressions_regular (A : ℝ) (swapped : Bool)
    (R : KernelJetRewriting K words) (z : Space (a+(((2+a)+R.extra)+1))) :
    ∀ j, (mixedMiddleCallExpressions C A swapped R j).RegularAt z :=
  fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr
    (mixedMiddleAnchorExpressions_regular C A swapped R z j)

theorem mixedMiddleCallExpressions_eval (A : ℝ) (swapped : Bool)
    (R : KernelJetRewriting K words) (z : Space (a+(((2+a)+R.extra)+1))) :
    (fun j => (mixedMiddleCallExpressions C A swapped R j).eval z) =
      (fun j => (mixedMiddleAnchorExpressions C A swapped R j).eval z) := by
  ext j
  exact liftCallFreeTerminal_eval _ _ _ _

variable {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

def mixedMiddleAdmittedGraph (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalAdmittedSourceGraph (mixedFirstTransferGraph C V.cut R hzero) V.middleCall
    (mixedMiddleCallExpressions C V.cut swapped R)
    (fun z _ => mixedMiddleCallExpressions_regular C V.cut swapped R z)

theorem mixedMiddleAdmittedGraph_admitted (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleAdmittedGraph C V swapped R hzero).base) :
    V.middleCall.arguments (fun j => (mixedMiddleCallExpressions C V.cut swapped R j).eval
      (Fin.append x ((mixedMiddleAdmittedGraph C V swapped R hzero).branch x))) ∈
        V.middleCall.primitive.kernel.domain := hx.2

/-- Append the full old, auxiliary and middle tuple on the SAME actual
source. Its independent source domain is retained in the ambient; its
open old base is chosen by actual admission, with no new source premise.
Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
def mixedMiddleCallGraph (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalSourceArgumentGraph (mixedMiddleAdmittedGraph C V swapped R hzero) V.middleCall
    (mixedMiddleCallExpressions C V.cut swapped R)
    (fun z _ => mixedMiddleCallExpressions_regular C V.cut swapped R z)
    (fun _ hx => mixedMiddleAdmittedGraph_admitted C V swapped R hzero hx)

def mixedMiddleCallCalls (R : KernelJetRewriting K words) :=
  terminalAppendedCallFamily (mixedFirstTransferCalls R) V.middleCall

def mixedMiddleCallEquations (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalSourceArgumentEquations V.middleCall (mixedMiddleCallExpressions C V.cut swapped R)
    (mixedFirstTransferEquations C V.cut R hzero)

theorem mixedMiddleCallEquations_finite (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)))}
    (hz : z ∈ (mixedMiddleCallGraph C V swapped R hzero).ambient) :
    ∀ j, (mixedMiddleCallEquations C V swapped R hzero j).RegularAt z ∧
      (mixedMiddleCallEquations C V swapped R hzero j).eval z =
        (mixedMiddleCallGraph C V swapped R hzero).equation z j :=
  terminalSourceArgumentEquations_finite (mixedMiddleAdmittedGraph C V swapped R hzero) V.middleCall
    (mixedMiddleCallExpressions C V.cut swapped R) _ _ (mixedFirstTransferEquations C V.cut R hzero)
    (fun _ hy => mixedFirstTransferEquations_finite C V.cut R hzero hy) z hz

theorem mixedMiddleCallCalls_admitted (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)))}
    (hz : z ∈ (mixedMiddleCallGraph C V swapped R hzero).ambient) :
    ∀ j, (mixedMiddleCallCalls C V R j).arguments z ∈ (mixedMiddleCallCalls C V R j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted (mixedMiddleAdmittedGraph C V swapped R hzero) V.middleCall
    (mixedMiddleCallExpressions C V.cut swapped R) _ _
    (fun _ hy => mixedFirstTransferCalls_admitted C V.cut R hzero hy) z hz

end Hilbert16.RawPackets
