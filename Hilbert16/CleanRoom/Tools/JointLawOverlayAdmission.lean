import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Source admissions on angular frame overlays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {D : DatumFamily Y}
  {R S W : PacketRequest m n k b} {ι : Type}

/-- Read the same cutoff germs and band lifts on the base test of an overlay. -/
def overlayBaseFlag {K : PacketCore Tag F n b} {T : PacketTest F n b (R.frameOverlay W)}
    (E : PacketFlagEvaluation K T) : PacketFlagEvaluation K (frameTestRetype T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

end Hilbert16.CleanRoom.JointGrowth
