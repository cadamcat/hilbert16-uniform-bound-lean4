import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieceIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieceOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Four ordinary operations retain the three actual source rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- All bounded operations and the three original independent large
call rooms use one further subsequence of the same actual paths. -/
structure MixedZeroSlopeSecondaryOperationData {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  operation : (Bool × Bool) → MixedFiniteFlowOperation C
  converges : ∀ i, Tendsto (fun n => D.secondaryPieceArguments T.cutData.cut
    (T.subsequence (subsequence n)) i.1 i.2) atTop (𝓝 (operation i).operation.center)
  admitted : ∀ n i, D.secondaryPieceArguments T.cutData.cut
    (T.subsequence (subsequence n)) i.1 i.2 ∈
      ball (operation i).operation.center (operation i).operation.radius
  middleRoom : LargeTerminalCallRoom U.middleCall
    (fun n => mixedUndampedMiddleAnchor C U.cut D.selection.swapped
      (D.originalPoint (T.subsequence (subsequence n))))
  room : ∀ left, LargeTerminalCallRoom (D.source left).call
    (fun n => D.secondaryArguments T.cutData.cut (T.subsequence (subsequence n)) left)

/-- The four finite tuples and whole working paths construct four
ordinary operations together; all three actual source chambers survive.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_zero_slope_secondary_operations {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) : Nonempty (MixedZeroSlopeSecondaryOperationData T) := by
  obtain ⟨σ,hσ,F,hconv,had⟩ := T.piece_operations
  exact ⟨{ subsequence := σ,strictMono := hσ,operation := F,converges := hconv,admitted := had
           middleRoom := terminalCallRoom_subsequence U.middleCall
             (fun n => mixedUndampedMiddleAnchor C U.cut D.selection.swapped
               (D.originalPoint (T.subsequence n))) σ hσ.tendsto_atTop T.middleRoom
           room := fun left => terminalCallRoom_subsequence (D.source left).call
             (fun n => D.secondaryArguments T.cutData.cut (T.subsequence n) left)
             σ hσ.tendsto_atTop (T.room left) }⟩

theorem MixedZeroSlopeSecondaryOperationData.value_identity {D : MixedZeroSlopeEndpointData U}
    {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)
    (n : ℕ) (i : Bool × Bool) :
    (O.operation i).operation.value
      (D.secondaryPieceArguments T.cutData.cut (T.subsequence (O.subsequence n)) i.1 i.2) =
      K.solution (D.originalPoint (T.subsequence (O.subsequence n)))
        (D.secondaryPieceTime T.cutData.cut (T.subsequence (O.subsequence n)) i.1 i.2 1) :=
  (O.operation i).secondaryPiece_identity D T.cutData.cut T.cutData.positive.le
    (T.subsequence (O.subsequence n)) i.1 i.2 (T.tail (O.subsequence n) i.1).1.le
    (ball_subset_ball (by linarith [(O.operation i).operation.radius_positive]) (O.admitted n i))

end Hilbert16.RawPackets
