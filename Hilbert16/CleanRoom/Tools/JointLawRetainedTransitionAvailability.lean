import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionExtension
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionState
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # Availability with a retained transition inventory -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}

/-- The selected history keeps the original native history with the
transition inventory visible at its current request. -/
structure RetainedTransitionHistory (V : PacketAvailability C plan) where
  native : V.History
  transitions : List (TransitionRequest m)
  paid : ∀ t ∈ transitions, t ∈ (V.state native).request.transitions

namespace RetainedTransitionHistory

variable {V : PacketAvailability C plan}

def state (h : RetainedTransitionHistory V) : PacketPathState C :=
  retainTransitionState (V.state h.native) h.transitions h.paid

theorem nativeLater (h : RetainedTransitionHistory V) {R : PacketRequest m n k b}
    (later : LaterRequestExtension h.state.request R) :
    LaterRequestExtension (V.state h.native).request
      (restorePreparedTransitions (V.state h.native).request R) :=
  restorePreparedTransitions_later h.paid later

end RetainedTransitionHistory

end Hilbert16.CleanRoom.JointGrowth
