import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The last original argument vector on a finite regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedLastArgumentExtra (a : ℕ) (S : MixedSpec) (r : ℕ) :=
  MixedMiddleTransferExtra a S r+a

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

def mixedLastArgumentGraph (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalExpressionGraphExtension (mixedMiddleTransferGraph C V swapped R hzero)
    (mixedLastArgumentExpressions C V R) (fun z _ => mixedLastArgumentExpressions_regular C V R z)

def mixedLastArgumentCalls (R : KernelJetRewriting K words) :=
  fun j => terminalExtendCall a (mixedMiddleTransferCalls C V R j)

def mixedLastArgumentEquations (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalStateEquationExpressions (mixedMiddleTransferEquations C V swapped R hzero)
    (mixedLastArgumentExpressions C V R)

theorem mixedLastArgumentEquations_finite (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+MixedLastArgumentExtra a S R.extra)}
    (hz : z ∈ (mixedLastArgumentGraph C V swapped R hzero).ambient) :
    ∀ j, (mixedLastArgumentEquations C V swapped R hzero j).RegularAt z ∧
      (mixedLastArgumentEquations C V swapped R hzero j).eval z =
        (mixedLastArgumentGraph C V swapped R hzero).equation z j :=
  terminalStateEquationExpressions_finite (mixedMiddleTransferGraph C V swapped R hzero)
    (mixedMiddleTransferEquations C V swapped R hzero)
    (fun _ hy => mixedMiddleTransferEquations_finite C V swapped R hzero hy)
    (mixedLastArgumentExpressions C V R) (fun z _ => mixedLastArgumentExpressions_regular C V R z) z hz

theorem mixedLastArgumentCalls_admitted (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+MixedLastArgumentExtra a S R.extra)}
    (hz : z ∈ (mixedLastArgumentGraph C V swapped R hzero).ambient) :
    ∀ j, (mixedLastArgumentCalls C V R j).arguments z ∈ (mixedLastArgumentCalls C V R j).primitive.kernel.domain := by
  intro j
  rw [mixedLastArgumentCalls,terminalExtendCall_arguments]
  exact mixedMiddleTransferCalls_admitted C V swapped R hzero hz j

/-- The last arguments are appended by independent unit equations.
Their actual old values hold throughout the open middle base with an
interior cut. Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedLastArgumentGraph_branch_actual (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleTransferGraph C V swapped R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedLastArgumentGraph C V swapped R hzero).branch x =
      Fin.append ((mixedMiddleTransferGraph C V swapped R hzero).branch x)
        (mixedDampedEndpointArguments C V.cut false x) := by
  rw [mixedLastArgumentGraph,terminalExpressionGraphExtension_branch,
    mixedLastArgumentExpressions_eval C V swapped R hzero hx hcut]

def mixedLastArgumentSlots (r : ℕ) : Fin a ↪ Fin (a+MixedLastArgumentExtra a S r) :=
  terminalExtensionNewEmbedding a (MixedMiddleTransferExtra a S r) a

theorem mixedLastArgumentSlots_actual (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleTransferGraph C V swapped R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    terminalGraphArguments (mixedLastArgumentGraph C V swapped R hzero)
      (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) R.extra)) x =
        mixedDampedEndpointArguments C V.cut false x := by
  change (fun j => (Fin.append x ((mixedLastArgumentGraph C V swapped R hzero).branch x))
    (terminalExtensionNewEmbedding a (MixedMiddleTransferExtra a S R.extra) a j)) = _
  rw [terminalExtensionNewEmbedding_projection,mixedLastArgumentGraph_branch_actual C V swapped R hzero hx hcut,
    terminalExtensionNewProjection_append]

theorem mixedLastArgumentCalls_sources (R : KernelJetRewriting K words)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (mixedMiddleTransferCalls C V R j).primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (mixedLastArgumentCalls C V R j).primitive.library := sources

theorem mixedLastArgumentCalls_regimes (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (point : ℕ → Space a)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (mixedMiddleTransferCalls C V R j)
      (fun n => Fin.append (point n) ((mixedMiddleTransferGraph C V swapped R hzero).branch (point n))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedLastArgumentCalls C V R j)
      (fun n => Fin.append (point n) ((mixedLastArgumentGraph C V swapped R hzero).branch (point n)))) := by
  intro j
  obtain ⟨room⟩ := regimes j
  refine ⟨terminalExtendedCallRegime a (mixedMiddleTransferCalls C V R j) _ _ ?_ room⟩
  intro n
  rw [mixedLastArgumentGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]

end Hilbert16.RawPackets
