import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Exact prepared states on polynomial replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {D : DatumFamily Y}
  {X : PacketTuple C s} {p : PacketPolynomial s} {context : Fin t} {input : Fin s → Fin t}
  {Ctx : PacketData C}

private theorem polynomialStateOnContext_of_same_member
    {K : PacketCore Tag F n b} {S : PacketRequest m n k b}
    {T : PacketTest F n b S} {marks : Bool → Fin m → Tag} {old new : PacketPathState K}
    (onContext : PolynomialStateOnContext old T marks)
    (request : new.request = old.request) (test : HEq (new.family.test ()) (old.family.test ()))
    (lift : (new.evaluation ()).lift = (old.evaluation ()).lift) :
    PolynomialStateOnContext new T marks := by
  obtain ⟨R, oldFamily, oldEval, oldBounds⟩ := old
  obtain ⟨Q, newFamily, newEval, newBounds⟩ := new
  dsimp only at request test lift
  subst Q
  have member : newFamily.test () = oldFamily.test () := eq_of_heq test
  exact ⟨by simpa only [member] using onContext.path,
    by simpa only [member] using onContext.anchor,
    by
      change T.geometry.commonStart ≤ (newFamily.test ()).geometry.commonStart
      rw [member]
      exact onContext.start,
    lift.trans onContext.lifts,
    by
      change ∀ j, (newFamily.test ()).geometry.epsilon j = T.geometry.epsilon j
      rw [member]
      exact onContext.angles,
    by
      change ∀ sign j u, (newFamily.test ()).geometry.commonStart < u →
        ((newFamily.test ()).geometry.room sign j).good u = (T.geometry.room sign j).good u
      rw [member]
      exact onContext.good⟩

end Hilbert16.CleanRoom.JointGrowth
