import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieceIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieceOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Four ordinary operations retain the three actual source rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- All bounded operations and the three original independent large
call rooms use one further subsequence of the same actual paths. -/
structure MixedBoundaryLargeSecondaryOperationData {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  operation : (Bool × Bool) → MixedFiniteFlowOperation D.referenceCertificate
  converges : ∀ i, Tendsto (fun n => T.secondaryPieceArguments B.cutData.cut
    (B.subsequence (subsequence n)) i.1 i.2) atTop (𝓝 (operation i).operation.center)
  admitted : ∀ n i, T.secondaryPieceArguments B.cutData.cut
    (B.subsequence (subsequence n)) i.1 i.2 ∈
      ball (operation i).operation.center (operation i).operation.radius
  middleRoom : T.SelectedMiddleRoom (fun n => B.subsequence (subsequence n))
  room_family : Nonempty (T.SelectedSecondaryRooms B.cutData.cut (fun n => B.subsequence (subsequence n)))

def MixedBoundaryLargeSecondaryOperationData.room {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B) :
    T.SelectedSecondaryRooms B.cutData.cut (fun n => B.subsequence (O.subsequence n)) :=
  Classical.choice O.room_family

/-- The four finite tuples and whole working paths construct four
ordinary operations together; all three actual source chambers survive.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_boundary_large_secondary_operations {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) : Nonempty (MixedBoundaryLargeSecondaryOperationData B) := by
  obtain ⟨σ,hσ,Q,hconv,had⟩ := B.piece_operations
  exact ⟨{ subsequence := σ,strictMono := hσ,operation := Q,converges := hconv,admitted := had
           middleRoom := terminalCallRoom_subsequence F.middleCall
             (fun n => F.middleAnchor
               (T.originalPoint (B.subsequence n))) σ hσ.tendsto_atTop B.middleRoom
           room_family := ⟨fun left => terminalCallRoom_subsequence (T.source left).call
             (fun n => T.secondaryArguments B.cutData.cut (B.subsequence n) left)
             σ hσ.tendsto_atTop (B.room left)⟩ }⟩

theorem MixedBoundaryLargeSecondaryOperationData.value_identity {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B)
    (n : ℕ) (i : Bool × Bool) :
    (O.operation i).operation.value
      (T.secondaryPieceArguments B.cutData.cut (B.subsequence (O.subsequence n)) i.1 i.2) =
      K.solution (T.originalPoint (B.subsequence (O.subsequence n)))
        (T.secondaryPieceTime B.cutData.cut (B.subsequence (O.subsequence n)) i.1 i.2 1) :=
  (O.operation i).boundarySecondaryPiece_identity T B.cutData.cut B.cutData.positive.le
    (B.subsequence (O.subsequence n)) i.1 i.2 (B.tail (O.subsequence n) i.1).1.le
    (ball_subset_ball (by linarith [(O.operation i).operation.radius_positive]) (O.admitted n i))

end Hilbert16.RawPackets
