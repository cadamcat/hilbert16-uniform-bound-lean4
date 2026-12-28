import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
/-! # The first endpoint output as an independent triangular state coordinate -/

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

/-- The new state is the full first endpoint expression, so its
triangular defining equation retains the same primitive source call.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def firstEndpointStateGraph : RegularGraph a (MixedFirstSourceExtra a S+1) :=
  terminalExpressionGraphExtension O.firstEndpointValueGraph
    (fun _ : Fin 1 => O.firstEndpointValueExpression) (fun _ hz _ => hz.2)

def firstEndpointStateCalls : Fin 1 → PrimitiveCall (a+(MixedFirstSourceExtra a S+1)) :=
  fun j => terminalExtendCall 1 (O.firstSourceCalls j)

def firstEndpointStateEquations :=
  terminalStateEquationExpressions O.firstSourceEquations (fun _ : Fin 1 => O.firstEndpointValueExpression)

theorem firstEndpointStateEquations_finite {z : Space (a+(MixedFirstSourceExtra a S+1))}
    (hz : z ∈ O.firstEndpointStateGraph.ambient) :
    ∀ j, (O.firstEndpointStateEquations j).RegularAt z ∧
      (O.firstEndpointStateEquations j).eval z = O.firstEndpointStateGraph.equation z j :=
  terminalStateEquationExpressions_finite O.firstEndpointValueGraph O.firstSourceEquations
    (fun _ hy => O.firstEndpointValueGraph_equations hy)
    (fun _ : Fin 1 => O.firstEndpointValueExpression) (fun _ hy _ => hy.2) z hz

theorem firstEndpointStateGraph_calls {z : Space (a+(MixedFirstSourceExtra a S+1))}
    (hz : z ∈ O.firstEndpointStateGraph.ambient) :
    ∀ j, (O.firstEndpointStateCalls j).arguments z ∈ (O.firstEndpointStateCalls j).primitive.kernel.domain := by
  intro j
  exact Eq.mpr (congrArg (fun y => y ∈ (O.firstSourceCalls j).primitive.kernel.domain)
    (terminalExtendCall_arguments (a := a) (d := MixedFirstSourceExtra a S) 1 (O.firstSourceCalls j) z))
      (O.firstEndpointValueGraph_calls hz j)

theorem firstEndpointStateGraph_branch (x : Space a) :
    O.firstEndpointStateGraph.branch x = Fin.append (O.firstEndpointValueGraph.branch x)
      (fun _ : Fin 1 => O.firstEndpointValueExpression.eval (Fin.append x (O.firstEndpointValueGraph.branch x))) := rfl

theorem firstEndpointStateGraph_old (x : Space a) :
    terminalExtensionOldProjection a (MixedFirstSourceExtra a S) 1
      (Fin.append x (O.firstEndpointStateGraph.branch x)) = Fin.append x (O.firstSourceGraph.branch x) := by
  exact (congrArg (fun v : Space (MixedFirstSourceExtra a S+1) =>
    terminalExtensionOldProjection a (MixedFirstSourceExtra a S) 1 (Fin.append x v))
      (O.firstEndpointStateGraph_branch x)).trans (terminalExtensionOldProjection_append x _ _)

theorem firstEndpointStateGraph_value {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (MixedFirstSourceExtra a S) 1
      (Fin.append x (O.firstEndpointStateGraph.branch x)) 0 = O.fullFirstValue x := by
  have hp := congrFun (terminalExtensionNewProjection_append x (O.firstEndpointValueGraph.branch x)
    (fun _ : Fin 1 => O.firstEndpointValueExpression.eval (Fin.append x (O.firstEndpointValueGraph.branch x)))) 0
  exact (congrArg (fun v : Space (MixedFirstSourceExtra a S+1) =>
    terminalExtensionNewProjection a (MixedFirstSourceExtra a S) 1 (Fin.append x v) 0)
      (O.firstEndpointStateGraph_branch x)).trans (hp.trans (O.firstEndpointValueExpression_eval hx))

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
