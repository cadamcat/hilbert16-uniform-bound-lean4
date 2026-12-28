import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFinalValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.TerminalAnnuli.MixedCoordinates
/-! # The literal divergent central coordinate survives the full graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def lastSourceCentralEmbedding (_O : MixedZeroSlopeSecondaryOperationData T) :
    Fin (MixedUndampedAnchorArity a S) ↪ Fin (a+MixedZeroLastSourceExtra a S) :=
  ((terminalExtensionNewEmbedding a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S)).trans
    (terminalExtensionOldEmbedding a (MixedZeroCentralExtra a S) a)).trans
      (terminalExtensionOldEmbedding a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S))

theorem lastSourceGraph_central (full : O.FullComposition) {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (Fin.append x (O.lastSourceGraph.branch x)) (O.lastSourceCentralEmbedding j)) =
      mixedUndampedMiddleAnchor C U.cut D.selection.swapped x := by
  let z := Fin.append x (O.lastSourceGraph.branch x)
  let y := Fin.append x (O.lastEndpointGraph.branch x)
  let w := Fin.append x (O.centralSourceGraph.branch x)
  have h1 : (fun j => z (terminalExtensionOldEmbedding a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S) j)) = y :=
    (terminalExtensionOldEmbedding_projection z).trans (O.lastSourceGraph_old x)
  have h2 : (fun j => y (terminalExtensionOldEmbedding a (MixedZeroCentralExtra a S) a j)) = w :=
    (terminalExtensionOldEmbedding_projection y).trans (O.lastEndpointGraph_old x)
  have h3 := (terminalExtensionNewEmbedding_projection w).trans
    ((O.centralSourceGraph_anchor hx).trans (O.centralComposedAnchor_original full hx))
  exact (congrArg (fun v : Space (a+(MixedZeroCentralExtra a S+a)) => fun j =>
    v (terminalExtensionOldEmbedding a (MixedZeroCentralExtra a S) a
      (terminalExtensionNewEmbedding a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S) j))) h1).trans
        ((congrArg (fun v : Space (a+MixedZeroCentralExtra a S) => fun j =>
          v (terminalExtensionNewEmbedding a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S) j)) h2).trans h3)

def zeroSlopeMiddleClockCoordinate (O : MixedZeroSlopeSecondaryOperationData T) :
    Fin (a+MixedZeroLastSourceExtra a S) :=
  O.lastSourceCentralEmbedding ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))

/-- The same divergent central length remains a literal graph coordinate
after both final endpoint and source extensions.
Source: 10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem finalValueGraph_clock (full : O.FullComposition) {x : Space a} (hx : x ∈ O.fullDomain) :
    (Fin.append x (O.finalValueGraph.branch x)) O.zeroSlopeMiddleClockCoordinate =
      mixedReciprocalMiddleLength U.cut (C.layout x).1 (C.layout x).2.1 := by
  have h := congrFun (O.lastSourceGraph_central full hx)
    ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))
  change (Fin.append x (O.lastSourceGraph.branch x)) O.zeroSlopeMiddleClockCoordinate = _
  rw [show (Fin.append x (O.lastSourceGraph.branch x)) O.zeroSlopeMiddleClockCoordinate = _ from h]
  simp [mixedUndampedMiddleAnchor,mixedUndampedMiddleArguments,mixedEquiv,mixedEquivLin]
  rfl

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
