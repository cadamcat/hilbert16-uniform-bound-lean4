import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Tools.JointLawOfListLaw
/-! # Joint responses of guarded prepared answers -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (PreparedJointLaw replyReferenceRequest refines_replyReference)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {ι : Type}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The common answer and ordinary room chosen for the datum plans of one request. -/
structure PreparedListJointPlan (S : PreparedListAnswers V L G LaterAsk) (D : ∀ e, PacketData (L e).core)
    (R : PacketRequest m n k b) where
  answer : S.Answer
  common : PacketRequest m n k b
  room : OrdinaryRoom n b
  on : S.On answer univ
  same : ∀ e, (S.working answer).member e = common
  small : room.smaller ⊆ common.ordinary.smaller
  large : room.larger ⊆ common.ordinary.larger
  pays : PaysFiniteRequest R common
  datum_working : ∀ e, ((D e).plan R).working = common.withRoom room

namespace PreparedListJointPlan

variable {S : PreparedListAnswers V L G LaterAsk} {D : ∀ e, PacketData (L e).core}
  {R : PacketRequest m n k b}

end PreparedListJointPlan

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
