import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelRewritingValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstArgumentGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # A finite regular graph for the actual first endpoint transfer state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))}

def mixedFirstTransferGraph (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :
    RegularGraph a (((2+a)+R.extra)+1) :=
  terminalExpressionGraphExtension (mixedFirstPullbackGraph C A R hzero)
    (fun _ : Fin 1 => mixedFirstPullbackValue R hzero)
    (fun _ hz _ => mixedFirstPullbackValue_regular C A R hzero hz)

def mixedFirstTransferCalls (R : KernelJetRewriting K words) :=
  fun j => terminalExtendCall 1 (mixedFirstPullbackCalls R j)

def mixedFirstTransferEquations (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalStateEquationExpressions (mixedFirstPullbackEquations C A R)
    (fun _ : Fin 1 => mixedFirstPullbackValue R hzero)

theorem mixedFirstTransferEquations_finite (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+(((2+a)+R.extra)+1))} (hz : z ∈ (mixedFirstTransferGraph C A R hzero).ambient) :
    ∀ j, (mixedFirstTransferEquations C A R hzero j).RegularAt z ∧
      (mixedFirstTransferEquations C A R hzero j).eval z = (mixedFirstTransferGraph C A R hzero).equation z j :=
  terminalStateEquationExpressions_finite (mixedFirstPullbackGraph C A R hzero)
    (mixedFirstPullbackEquations C A R) (fun _ hy => mixedFirstPullbackEquations_finite C A R hzero hy)
    (fun _ : Fin 1 => mixedFirstPullbackValue R hzero)
    (fun _ hy _ => mixedFirstPullbackValue_regular C A R hzero hy) z hz

theorem mixedFirstTransferCalls_admitted (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+(((2+a)+R.extra)+1))} (hz : z ∈ (mixedFirstTransferGraph C A R hzero).ambient) :
    ∀ j, (mixedFirstTransferCalls R j).arguments z ∈ (mixedFirstTransferCalls R j).primitive.kernel.domain := by
  intro j
  rw [mixedFirstTransferCalls,terminalExtendCall_arguments]
  exact mixedFirstPullbackCalls_admitted C A R hzero hz j

/-- The first endpoint transfer is a new state with a unit state
equation. It is computed by the SAME complete endpoint reduction, with
no moving-time solution value in the defining expression.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedFirstTransferGraph_branch (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {x : Space a} (hx : x ∈ (mixedFirstTransferGraph C A R hzero).base) :
    (mixedFirstTransferGraph C A R hzero).branch x =
      Fin.append ((mixedFirstPullbackGraph C A R hzero).branch x)
        (fun _ : Fin 1 => K.transfer (mixedDampedEndpointArguments C A true x)) := by
  rw [mixedFirstTransferGraph,terminalExpressionGraphExtension_branch]
  apply congrArg (Fin.append ((mixedFirstPullbackGraph C A R hzero).branch x))
  funext j
  exact mixedFirstPullbackValue_eval C A R hzero hx

theorem mixedFirstTransferCalls_sources (R : KernelJetRewriting K words)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (R.call j).primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (mixedFirstTransferCalls R j).primitive.library :=
  terminalImplicitCallFamily_sources (mixedFirstArgumentCalls a) R.call (mixedFirstArgumentSlots a)
    (fun j => j.elim0) sources

/-- The complete inner tuple projects to the SAME reduction's branch,
so every independent regime, including its ambient auxiliary guard,
survives the pullback and the transfer-state extension.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:838–871. -/
theorem mixedFirstTransferCalls_regimes (A : ℝ) (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ (mixedFirstTransferGraph C A R hzero).base)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (R.call j)
      (fun n => Fin.append (mixedDampedEndpointArguments C A true (sequence n))
        (R.graph.branch (mixedDampedEndpointArguments C A true (sequence n)))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedFirstTransferCalls R j)
      (fun n => Fin.append (sequence n) ((mixedFirstTransferGraph C A R hzero).branch (sequence n)))) := by
  let G := mixedReciprocalFirstArgumentGraph C A
  let H := terminalKernelRewritingValueGraph R hzero
  let F := mixedFirstPullbackGraph C A R hzero
  have heq : (fun n => Fin.append (terminalGraphArguments G (terminalSlotProjection (mixedFirstArgumentSlots a)) (sequence n))
      (H.branch (terminalGraphArguments G (terminalSlotProjection (mixedFirstArgumentSlots a)) (sequence n)))) =
      (fun n => Fin.append (mixedDampedEndpointArguments C A true (sequence n))
        (R.graph.branch (mixedDampedEndpointArguments C A true (sequence n)))) := by
    funext n
    rw [mixedFirstArgumentSlots_actual C A ((mixedFirstPullbackGraph_base C A R hzero (sequence n)).mp (hbase n)).1]
    rfl
  have inner (j : Fin R.callCount) : Nonempty (TerminalCallSequenceRegime (R.call j)
      (fun n => Fin.append (terminalGraphArguments G (terminalSlotProjection (mixedFirstArgumentSlots a)) (sequence n))
        (H.branch (terminalGraphArguments G (terminalSlotProjection (mixedFirstArgumentSlots a)) (sequence n))))) := by
    rw [heq]
    exact regimes j
  have full := terminalImplicitCallFamily_regimes G H (mixedFirstArgumentCalls a) R.call
    (mixedFirstArgumentSlots a) sequence (fun j => j.elim0) inner
  intro j
  obtain ⟨room⟩ := full j
  refine ⟨terminalExtendedCallRegime 1 (mixedFirstPullbackCalls R j) _ _ ?_ room⟩
  intro n
  rw [mixedFirstTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]
  rfl

end Hilbert16.RawPackets
