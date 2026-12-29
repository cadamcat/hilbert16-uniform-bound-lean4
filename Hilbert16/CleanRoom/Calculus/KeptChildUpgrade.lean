import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.NumberNewJoinError
import Hilbert16.CleanRoom.Calculus.TerminalChildOldJoinClock
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
/-! # Uniform child upgrades which keep the family's rooms and lifts

A clean-room variant of `UniformChildUpgrade` with two more fields: the contour state of every upgrade has the lift of
the member, and the selected room of the band lies in the room of the family's member. The first holds by construction:
the contour state is the next family's member, which keeps the lifts along the child step. The second holds once the
next family's rooms of the band lie in the family's (nested successors). Then the selected geometry has the band
logarithms of the family's member on its room.
Source: `03-separation.tex:91–112,1065–1116,1240–1256,1336–1427`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Tests equal up to their requests have the same rooms. -/
theorem room_eq_of_heq {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (h : HEq T T') (sign : Bool) (j : Fin m) : T.geometry.room sign j = T'.geometry.room sign j := by
  subst hR
  rw [eq_of_heq h]

end Hilbert16.CleanRoom.Cleanup
