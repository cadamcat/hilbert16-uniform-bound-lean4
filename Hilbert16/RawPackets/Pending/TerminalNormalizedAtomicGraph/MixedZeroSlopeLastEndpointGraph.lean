import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralValueExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The final outer endpoint as an independent finite argument block -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

/-- The final outer endpoint has its own independent argument coordinates.
Both previous primitive calls remain independently admitted on the full
ambient graph, and its finite equations have an identity diagonal block.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def lastEndpointGraph : RegularGraph a (MixedZeroCentralExtra a S+a) :=
  terminalExpressionGraphExtension O.centralSourceGraph O.lastEndpointExpressions
    (fun _ hz => O.lastEndpointExpressions_regular hz)

def lastEndpointCalls : Fin 2 → PrimitiveCall (a+(MixedZeroCentralExtra a S+a)) :=
  fun j => terminalExtendCall a (O.centralSourceCalls j)

def lastEndpointEquations :=
  terminalStateEquationExpressions O.centralSourceEquations O.lastEndpointExpressions

theorem lastEndpointEquations_finite {z : Space (a+(MixedZeroCentralExtra a S+a))}
    (hz : z ∈ O.lastEndpointGraph.ambient) :
    ∀ j, (O.lastEndpointEquations j).RegularAt z ∧
      (O.lastEndpointEquations j).eval z = O.lastEndpointGraph.equation z j :=
  terminalStateEquationExpressions_finite O.centralSourceGraph O.centralSourceEquations
    (fun _ hy => O.centralSourceEquations_finite hy) O.lastEndpointExpressions
    (fun _ hy => O.lastEndpointExpressions_regular hy) z hz

theorem lastEndpointGraph_calls {z : Space (a+(MixedZeroCentralExtra a S+a))}
    (hz : z ∈ O.lastEndpointGraph.ambient) :
    ∀ j, (O.lastEndpointCalls j).arguments z ∈ (O.lastEndpointCalls j).primitive.kernel.domain := by
  intro j
  exact Eq.mpr (congrArg (fun y => y ∈ (O.centralSourceCalls j).primitive.kernel.domain)
    (terminalExtendCall_arguments (a := a) (d := MixedZeroCentralExtra a S) a (O.centralSourceCalls j) z))
      (O.centralSourceGraph_calls hz j)

theorem lastEndpointGraph_old (x : Space a) :
    terminalExtensionOldProjection a (MixedZeroCentralExtra a S) a
      (Fin.append x (O.lastEndpointGraph.branch x)) = Fin.append x (O.centralSourceGraph.branch x) := by
  have hb : O.lastEndpointGraph.branch x = Fin.append (O.centralSourceGraph.branch x)
      (fun j => (O.lastEndpointExpressions j).eval (Fin.append x (O.centralSourceGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedZeroCentralExtra a S+a) =>
    terminalExtensionOldProjection a (MixedZeroCentralExtra a S) a (Fin.append x v)) hb).trans
      (terminalExtensionOldProjection_append x _ _)

theorem lastEndpointGraph_arguments {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S) a
      (Fin.append x (O.lastEndpointGraph.branch x)) = O.fullRightArguments x := by
  have hb : O.lastEndpointGraph.branch x = Fin.append (O.centralSourceGraph.branch x)
      (fun j => (O.lastEndpointExpressions j).eval (Fin.append x (O.centralSourceGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedZeroCentralExtra a S+a) =>
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S) a (Fin.append x v)) hb).trans
      ((terminalExtensionNewProjection_append x _ _).trans (O.lastEndpointExpressions_eval hx))

theorem lastEndpointGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.lastEndpointCalls j).primitive.library :=
  O.centralSourceGraph_sources

theorem lastEndpointGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.lastEndpointCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.lastEndpointGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
  intro j
  obtain ⟨room⟩ := O.centralSourceGraph_regimes full j
  exact ⟨terminalExtendedCallRegime a (O.centralSourceCalls j) _ _
    (fun n => O.lastEndpointGraph_old _) room⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
