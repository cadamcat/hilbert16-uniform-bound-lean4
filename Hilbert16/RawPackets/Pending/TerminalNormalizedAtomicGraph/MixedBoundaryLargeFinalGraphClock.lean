import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFinalValueGraph
/-! # The literal divergent central coordinate survives the full graph -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def lastSourceCentralEmbedding (_O : MixedBoundaryLargeSecondaryOperationData B) :
    Fin (MixedBoundaryLargeAnchorArity a D.spec) ↪ Fin (a+MixedBoundaryLargeLastSourceExtra a D.spec) :=
  ((terminalExtensionNewEmbedding a (MixedBoundaryFirstSourceExtra a D.spec+1) (MixedBoundaryLargeAnchorArity a D.spec)).trans
    (terminalExtensionOldEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec))).trans
      (terminalExtensionOldEmbedding a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec))

theorem lastSourceGraph_central (full : O.FullComposition) {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (Fin.append x (O.lastSourceGraph.branch x)) (O.lastSourceCentralEmbedding j)) =
      F.middleAnchor x := by
  let z := Fin.append x (O.lastSourceGraph.branch x)
  let y := Fin.append x (O.lastEndpointGraph.branch x)
  let w := Fin.append x (O.centralSourceGraph.branch x)
  have h1 : (fun j => z (terminalExtensionOldEmbedding a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec) j)) = y :=
    (terminalExtensionOldEmbedding_projection z).trans (O.lastSourceGraph_old x)
  have h2 : (fun j => y (terminalExtensionOldEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec) j)) = w :=
    (terminalExtensionOldEmbedding_projection y).trans (O.lastEndpointGraph_old x)
  have h3 := (terminalExtensionNewEmbedding_projection w).trans
    ((O.centralSourceGraph_anchor hx).trans (O.centralComposedAnchor_original full hx))
  exact (congrArg (fun v : Space (a+(MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec)) => fun j =>
    v (terminalExtensionOldEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec)
      (terminalExtensionNewEmbedding a (MixedBoundaryFirstSourceExtra a D.spec+1) (MixedBoundaryLargeAnchorArity a D.spec) j))) h1).trans
        ((congrArg (fun v : Space (a+MixedBoundaryLargeCentralExtra a D.spec) => fun j =>
          v (terminalExtensionNewEmbedding a (MixedBoundaryFirstSourceExtra a D.spec+1) (MixedBoundaryLargeAnchorArity a D.spec) j)) h2).trans h3)

def boundaryLargeMiddleClockCoordinate (O : MixedBoundaryLargeSecondaryOperationData B) :
    Fin (a+MixedBoundaryLargeLastSourceExtra a D.spec) :=
  O.lastSourceCentralEmbedding ((0 : Fin (MixedOriginalArity D.spec)).natAdd (a+1))

/-- The same divergent central length remains a literal graph coordinate
after both final endpoint and source extensions.
Source: 10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem finalValueGraph_clock (full : O.FullComposition) {x : Space a} (hx : x ∈ O.fullDomain) :
    (Fin.append x (O.finalValueGraph.branch x)) O.boundaryLargeMiddleClockCoordinate =
      mixedReciprocalMiddleLength F.cut (D.arguments x).1 (D.arguments x).2.1 := by
  have h := congrFun (O.lastSourceGraph_central full hx)
    ((0 : Fin (MixedOriginalArity D.spec)).natAdd (a+1))
  change (Fin.append x (O.lastSourceGraph.branch x)) O.boundaryLargeMiddleClockCoordinate = _
  rw [show (Fin.append x (O.lastSourceGraph.branch x)) O.boundaryLargeMiddleClockCoordinate = _ from h]
  simp [MixedBoundaryLargeSource.middleAnchor,MixedBoundaryLargeSource.arguments,mixedEquiv,mixedEquivLin]
  rfl

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
