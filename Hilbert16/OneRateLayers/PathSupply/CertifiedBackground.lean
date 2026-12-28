import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Background fits of certified families

Every member of a certified family is a selected state. Closed ordinary rooms
of the states inside the domains of the background coefficients give the
background fit of the family.
Source: 03-separation.tex:91–105; 04-calculus.tex:46–57,141–158.
-/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Certified families fit their backgrounds when the closed rooms of all
selected states lie in one set contained in every background coefficient domain.
Source: 03-separation.tex:91–105; 04-calculus.tex:46–57,141–158. -/
theorem certifiedBackground_of_closedRooms {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop)
    {U : Set (ComplexSpace n)}
    (domains : ∀ (l : Fin m) sign (ν : Space m),
      U ⊆ ((C.backgroundAtlas l).coefficient sign ν).domain)
    (rooms : ∀ h : V.History, closure (V.state h).request.ordinary.larger ⊆ U) :
    CertifiedBackground Certified := by
  intro R S _ l sign α terminal _
  have room := rooms (S.history 0)
  rw [S.request 0] at room
  exact room.trans (domains l sign _)

/-- Every later room of such a history fits all background coefficients.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem backgroundLater_of_closedRooms {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {U : Set (ComplexSpace n)}
    (domains : ∀ (l : Fin m) sign (ν : Space m),
      U ⊆ ((C.backgroundAtlas l).coefficient sign ν).domain)
    (rooms : ∀ h : V.History, closure (V.state h).request.ordinary.larger ⊆ U)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (Q : PacketRequest m n k b) (later : LaterRequestExtension R Q) :
    BackgroundRoomFits C (R.withRoom Q.ordinary) Q := by
  intro l sign α terminal _
  have room := rooms (S.history 0)
  rw [S.request 0] at room
  exact ((closure_mono later.1.2.2.2.2.2.2.2.2.2.2.2.2.1).trans room).trans (domains l sign _)

#print axioms certifiedBackground_of_closedRooms
#print axioms backgroundLater_of_closedRooms

end Hilbert16.Blueprint
