import Hilbert16.Blueprint.FlagCalculus.RetainedPacketStates
import Hilbert16.Blueprint.FlagCalculus.RetainedStateClosure
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Pending.AnchorAboveBackstep
import Hilbert16.Blueprint.Pending.IdentityRetainedPacketState
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

/-- Use histories Sigma h, RetainedPacketState V h; state is the recorded
actual state. Identity witnesses embed all original histories. For a
later request Q, raise ONLY its backstep to max(Q.backstep,currentAnchor+1)
and call the original V.next on the underlying history. Its anchor is at least
that backstep by backstep_le_workingAnchor; return its identity witness.
Refines.trans and the retained request equality prove requested/compatible.
All non-backstep request contents agree with the underlying history;
old joins agree by epsilon/good and actual paths/lifts by same_path/lifts.
Clock/gap entries follow from ControlledPacketTests comparison fields.
through_anchors uses original histories embedded by identity witnesses.
No new actual functions, germs or interpolation bounds are manufactured.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:34–42. -/
theorem adjoin_retained_packet_states
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (V : PacketPathSupply C D) :
    ∃ (W : PacketPathSupply C D) (old : V.History → W.History)
      (added : ∀ h : V.History, RetainedPacketState V h → W.History),
      (∀ h, W.state (old h) = V.state h) ∧
      ∀ h S, W.state (added h S) = S.state := by
  exact adjoin_retained_packet_states_proof V

end Hilbert16.Blueprint

#print axioms Hilbert16.Blueprint.adjoin_retained_packet_states
