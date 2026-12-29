import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
/-! # Joint responses at the selected scheduled cuts -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {ι : Type}

/-- The common answer and ordinary room chosen for the datum plans of one request. -/
structure ScheduledJointPlan (S : PreparedListAnswerData V L G) (D : ∀ e, PacketData (L e).core)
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

namespace ScheduledJointPlan

variable {S : PreparedListAnswerData V L G} {D : ∀ e, PacketData (L e).core}
  {R : PacketRequest m n k b}

end ScheduledJointPlan

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
