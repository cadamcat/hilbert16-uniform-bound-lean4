import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.ExponentialSamples
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.OneRateLayers.PathSupply.Pending.StartRestrictedFamilyControls
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
/-! # Exact prepared states on polynomial replies -/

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
