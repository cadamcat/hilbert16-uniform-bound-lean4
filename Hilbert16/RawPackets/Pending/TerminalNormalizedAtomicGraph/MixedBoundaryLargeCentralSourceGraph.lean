import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Two actual source calls with independent admission on a finite central graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedBoundaryLargeCentralExtra (a : ℕ) (S : MixedSpec) :=
  (MixedBoundaryFirstSourceExtra a S+1)+MixedBoundaryLargeAnchorArity a S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData


theorem centralArgumentExpressions_admitted {x : Space a} (hx : x ∈ O.firstEndpointStateGraph.base) :
    F.middleCall.arguments (fun j => (O.centralArgumentExpressions j).eval
      (Fin.append x (O.firstEndpointStateGraph.branch x))) ∈ F.middleCall.primitive.kernel.domain := by
  have ha := congrArg F.middleCall.arguments (O.centralArgumentExpressions_eval hx.1)
  have hb := (O.centralComposedAnchor_arguments x)
  exact Eq.mpr (congrArg (fun y => y ∈ F.source.room.kernel.domain) (ha.trans hb)) hx.1.1.2

/-- The central source has its own independent argument block and
admission, while the first source call and its full ordinary room remain
unchanged under the coordinate extension.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def centralSourceGraph : RegularGraph a (MixedBoundaryLargeCentralExtra a D.spec) :=
  terminalSourceArgumentGraph O.firstEndpointStateGraph F.middleCall O.centralArgumentExpressions
    (fun _ _ => O.centralArgumentExpressions_regular) (fun _ hx => O.centralArgumentExpressions_admitted hx)

def centralSourceCalls := terminalAppendedCallFamily O.firstEndpointStateCalls F.middleCall

def centralSourceEquations :=
  terminalSourceArgumentEquations F.middleCall O.centralArgumentExpressions O.firstEndpointStateEquations

theorem centralSourceEquations_finite {z : Space (a+MixedBoundaryLargeCentralExtra a D.spec)}
    (hz : z ∈ O.centralSourceGraph.ambient) :
    ∀ j, (O.centralSourceEquations j).RegularAt z ∧
      (O.centralSourceEquations j).eval z = O.centralSourceGraph.equation z j :=
  terminalSourceArgumentEquations_finite O.firstEndpointStateGraph F.middleCall O.centralArgumentExpressions
    _ _ O.firstEndpointStateEquations (fun _ hy => O.firstEndpointStateEquations_finite hy) z hz

theorem centralSourceGraph_calls {z : Space (a+MixedBoundaryLargeCentralExtra a D.spec)}
    (hz : z ∈ O.centralSourceGraph.ambient) :
    ∀ j, (O.centralSourceCalls j).arguments z ∈ (O.centralSourceCalls j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted O.firstEndpointStateGraph F.middleCall O.centralArgumentExpressions
    _ _ (fun _ hy => O.firstEndpointStateGraph_calls hy) z hz

theorem centralSourceGraph_anchor {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (MixedBoundaryFirstSourceExtra a D.spec+1) (MixedBoundaryLargeAnchorArity a D.spec)
      (Fin.append x (O.centralSourceGraph.branch x)) = O.centralComposedAnchor x := by
  have hb : O.centralSourceGraph.branch x = Fin.append (O.firstEndpointStateGraph.branch x)
      (fun j => (O.centralArgumentExpressions j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedBoundaryLargeCentralExtra a D.spec) =>
    terminalExtensionNewProjection a (MixedBoundaryFirstSourceExtra a D.spec+1) (MixedBoundaryLargeAnchorArity a D.spec)
      (Fin.append x v)) hb).trans ((terminalExtensionNewProjection_append x _ _).trans (O.centralArgumentExpressions_eval hx))

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
