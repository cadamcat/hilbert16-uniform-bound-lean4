import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineLaw
import Hilbert16.CleanRoom.Tools.JointLawAffineAdmission
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # Retaining the admission of an affine list answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (replyReferenceRequest refines_replyReference)

variable {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) (W : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve)

/-- Affine transport preserves the absolute earlier backstep allowance
of the selected working request.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:42–64,95–127`. -/
theorem pullRequest_replyReference :
    pullRequest b c L (replyReferenceRequest W reserve nonnegative) =
      replyReferenceRequest (pullRequest b c L W) reserve nonnegative :=
  rfl

variable {ι : Type}

/-- Use the pushed earlier family as the old admission. The working read
commutes with this push.
Source: `04-calculus.tex:42–64,95–127,223–241`. -/
theorem pushPrepared_affine_reading
    (A : ControlledPacketTests F c
      (replyReferenceRequest (pullRequest b c L W) reserve nonnegative) ι) :
    pushControlled b c L (A.weaken (refines_replyReference (pullRequest b c L W) nonnegative) rfl) =
      (pushControlled b c L
        ((pullRequest_replyReference L W nonnegative).symm ▸ A)).weaken
        (refines_replyReference W nonnegative) rfl := by
  change _ = (pushControlled b c L A).weaken (refines_replyReference W nonnegative) rfl
  exact pushControlled_weaken L A (refines_replyReference W nonnegative) rfl

#print axioms pullRequest_replyReference
#print axioms pushPrepared_affine_reading

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
