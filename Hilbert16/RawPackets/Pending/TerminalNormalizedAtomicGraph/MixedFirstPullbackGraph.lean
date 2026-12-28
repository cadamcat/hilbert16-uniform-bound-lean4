import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
/-! # The actual first mixed endpoint reduction on its original argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))}

def mixedFirstArgumentSlots (a : ℕ) : Fin a ↪ Fin (a+(2+a)) :=
  (Fin.natAddEmb 2).trans (Fin.natAddEmb a)

def mixedFirstArgumentCalls (a : ℕ) : Fin 0 → PrimitiveCall (a+(2+a)) :=
  fun j => terminalExtendCall a ((Fin.elim0 : Fin 0 → PrimitiveCall (a+2)) j)

theorem mixedFirstArgumentSlots_actual (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    terminalGraphArguments (mixedReciprocalFirstArgumentGraph C A)
      (terminalSlotProjection (mixedFirstArgumentSlots a)) x = mixedDampedEndpointArguments C A true x := by
  ext j
  change (Fin.append x ((mixedReciprocalFirstArgumentGraph C A).branch x))
    ((j.natAdd 2).natAdd a) = _
  rw [Fin.append_right,mixedReciprocalFirstArgumentGraph_branch C A hx,Fin.append_right]

def mixedFirstPullbackGraph (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :
    RegularGraph a ((2+a)+R.extra) :=
  terminalImplicitGraphPullback (mixedReciprocalFirstArgumentGraph C A)
    (terminalKernelRewritingValueGraph R hzero) (terminalSlotProjection (mixedFirstArgumentSlots a))

theorem mixedFirstPullbackGraph_base (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    (x : Space a) : x ∈ (mixedFirstPullbackGraph C A R hzero).base ↔
      x ∈ K.domain ∧ mixedDampedEndpointArguments C A true x ∈ R.graph.base := by
  change (x ∈ K.domain ∧ terminalGraphArguments (mixedReciprocalFirstArgumentGraph C A)
    (terminalSlotProjection (mixedFirstArgumentSlots a)) x ∈ R.graph.base) ↔ _
  constructor
  · rintro ⟨hx,ha⟩
    exact ⟨hx,by rwa [mixedFirstArgumentSlots_actual C A hx] at ha⟩
  · rintro ⟨hx,ha⟩
    exact ⟨hx,by rwa [mixedFirstArgumentSlots_actual C A hx]⟩

def mixedFirstPullbackCalls (R : KernelJetRewriting K words) :=
  terminalImplicitCallFamily (mixedFirstArgumentCalls a) R.call (mixedFirstArgumentSlots a)

def mixedFirstPullbackEquations (A : ℝ) (R : KernelJetRewriting K words) :=
  terminalImplicitEquationExpressions (mixedFirstArgumentSlots a)
    (mixedReciprocalFirstArgumentEquations C A) R.graph_expression

theorem mixedFirstPullbackEquations_finite (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+((2+a)+R.extra))} (hz : z ∈ (mixedFirstPullbackGraph C A R hzero).ambient) :
    ∀ j, (mixedFirstPullbackEquations C A R j).RegularAt z ∧
      (mixedFirstPullbackEquations C A R j).eval z = (mixedFirstPullbackGraph C A R hzero).equation z j :=
  terminalImplicitEquationExpressions_finite (mixedReciprocalFirstArgumentGraph C A)
    (terminalKernelRewritingValueGraph R hzero) (mixedFirstArgumentSlots a)
    (mixedReciprocalFirstArgumentEquations C A) R.graph_expression
    (fun _ hy => mixedReciprocalFirstArgumentEquations_finite C A hy)
    (fun _ hy => terminalKernelRewritingValueGraph_finite R hzero hy) hz

theorem mixedFirstPullbackCalls_admitted (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+((2+a)+R.extra))} (hz : z ∈ (mixedFirstPullbackGraph C A R hzero).ambient) :
    ∀ j, (mixedFirstPullbackCalls R j).arguments z ∈ (mixedFirstPullbackCalls R j).primitive.kernel.domain :=
  terminalImplicitCallFamily_admitted (mixedReciprocalFirstArgumentGraph C A)
    (terminalKernelRewritingValueGraph R hzero) (mixedFirstArgumentCalls a) R.call (mixedFirstArgumentSlots a)
    (fun _ _ j => j.elim0) (fun _ hy => terminalKernelRewritingValueGraph_calls R hzero hy) hz

def mixedFirstPullbackValue (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalImplicitInnerExpression (mixedFirstArgumentCalls a) (mixedFirstArgumentSlots a) (R.expression [] hzero)

theorem mixedFirstPullbackValue_regular (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+((2+a)+R.extra))} (hz : z ∈ (mixedFirstPullbackGraph C A R hzero).ambient) :
    (mixedFirstPullbackValue R hzero).RegularAt z :=
  (terminalImplicitInnerExpression_regular _ _ _ z).mpr
    (terminalKernelRewritingValueGraph_value_regular R hzero hz.2)

/-- The pulled-back expression is the exact original endpoint transfer
on its open original argument domain. The old independent argument map
is substituted only after the complete reduction's exact identity.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedFirstPullbackValue_eval (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {x : Space a} (hx : x ∈ (mixedFirstPullbackGraph C A R hzero).base) :
    (mixedFirstPullbackValue R hzero).eval (Fin.append x ((mixedFirstPullbackGraph C A R hzero).branch x)) =
      K.transfer (mixedDampedEndpointArguments C A true x) := by
  rw [mixedFirstPullbackValue,terminalImplicitInnerExpression_eval,mixedFirstPullbackGraph,terminalImplicitGraphPullback_inner]
  have hbase : terminalGraphArguments (mixedReciprocalFirstArgumentGraph C A)
      (terminalSlotProjection (mixedFirstArgumentSlots a)) x ∈ R.graph.base := hx.2
  change (R.expression [] hzero).eval (Fin.append _ (R.graph.branch _)) = _
  rw [← R.identity _ hbase [] hzero,mixedFirstArgumentSlots_actual C A
    ((mixedFirstPullbackGraph_base C A R hzero x).mp hx).1]
  rfl

end Hilbert16.RawPackets
