import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
/-! # Large last piece as a residual transfer

On the composition domain the last action state is the composed middle, so
the ordinary residual arguments carry the kernel transfer.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveA_large_last_transfer
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    {b : AdditiveAActionStableField S center} {B : StableResidualField b.spec center}
    {Qr : StableResidualSource B} {D : ℝ}
    {op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)}
    (hlast : pieces (!additiveAFirstEndpoint S) =
      .large center b B Qr D op)
    {x : Space a} (hx : x ∈ additiveACompositionDomain C Qm A pieces) :
    Qr.room.kernel.transfer (additiveAEndpointOrdinaryResidualArguments C A
        (!additiveAFirstEndpoint S) D op x) = K.transfer x := by
  have htr := additiveA_last_piece_transfer C Qm A hA pieces sequence hpieces hx
  rw [hlast] at htr
  have hstate := (additiveAEndpointActionState_ordered C A hA hx.1.1).2.2.1
  have hmid := (additiveA_full_composition C Qm A hA pieces sequence hpieces hx).2.2.1
  have hjoin : additiveAComposedMiddle C Qm A pieces x =
      additiveAEndpointActionState C A (!additiveAFirstEndpoint S) x 0 := by
    rw [hmid, ← hstate]
  rw [hjoin] at htr
  simpa [AdditiveAEndpointPiece.value, additiveAEndpointResidualStateArguments_original] using htr

end Hilbert16.RawPackets
