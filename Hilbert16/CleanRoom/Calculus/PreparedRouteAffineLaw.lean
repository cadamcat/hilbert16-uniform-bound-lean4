import Hilbert16.CleanRoom.AffineCoherence
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.AffineListed
/-! # Affine transport of rooms and selected listed laws -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.AffineListed
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (PreparedJointLaw)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {Y : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b} {order : ℕ}
  {later : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {later' : PacketRequest m n k c → PacketRequest m n k c → Prop}
  (L : Space n ≃L[ℝ] Space n)

/-- Each bound keeps its selected angle cap. The affine map pulls
back the ordinary neighbourhood for that bound.
Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
theorem PreparedRoomServices.affine (h : PreparedRoomServices V near) :
    PreparedRoomServices (affineServedChart (c := c) L V)
      (fun bound => complexAffineOrdinary b c L ⁻¹' near bound) := by
  intro bound
  obtain ⟨cap, depth, positive, neighbourhood, slow, serves⟩ := h bound
  refine ⟨cap, affineDepth L depth, positive, realNeighbourhood_affine L neighbourhood,
    slowBackgroundsIn_affine L slow, fun Q jet taylor capped => ?_⟩
  obtain ⟨jets, room⟩ := serves (pushRequest b c L Q) jet taylor capped
  exact ⟨jets, servesRoomsWith_affine L room⟩

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
