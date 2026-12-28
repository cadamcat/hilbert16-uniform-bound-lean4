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
/-! # The background room law along a history projection

A transported production which keeps the requests of its source histories and the background
atlas keeps the background room law of the certified families.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158.
-/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {V : PacketAvailability C plan}

/-- The source family of a certified image has the same request. -/
theorem SelectedHistoryFamily.ImageAlong.request_eq {C' : PacketCore Tag' F n b}
    {plan' : ∀ R : PacketRequest m n k b, PlannedPacketRequest C' R} {V' : PacketAvailability C' plan'}
    {base : V'.History → V.History} {rate rate' : ℝ} {O R : PacketRequest m n k b}
    {S : SelectedHistoryFamily V rate O} {S' : SelectedHistoryFamily V' rate' R}
    (requests : ∀ h, (V'.state h).request = (V.state (base h)).request)
    (image : S.ImageAlong base S') : O = R := by
  rw [← S.request 0, ← S'.request 0, requests, image.1 0]

/-- A production transported along histories with the same requests and the same background
coefficients has the background room law. -/
theorem UniformForwardAnchorProduction.transport_certifiedBackground
    (U : UniformForwardAnchorProduction C plan V) {C' : PacketCore Tag F n b}
    {plan' : ∀ R : PacketRequest m n k b, PlannedPacketRequest C' R} {V' : PacketAvailability C' plan'}
    (atlas : C'.backgroundAtlas = C.backgroundAtlas) (base : V'.History → V.History) (rate : ℝ)
    (growth : PacketRequest m n k b → ℝ)
    (requests : ∀ h, (V'.state h).request = (V.state (base h)).request) :
    CertifiedBackground (U.TransportCertificate (V' := V') base rate growth) := by
  intro R S certified
  obtain ⟨⟨O, S₀, image, old⟩, _⟩ := certified
  obtain rfl := image.request_eq requests
  intro l sign α last added
  rw [atlas]
  apply U.certified_background O S₀ old l sign α last
  simpa only [NewBackgroundLabel, atlas] using added

/-- A production transported along histories with the same requests and the same background
coefficients has the background law for later requests, when its ordinary fits are fits of the
source core. -/
theorem UniformForwardAnchorProduction.transport_certifiedBackground_later
    (U : UniformForwardAnchorProduction C plan V) {C' : PacketCore Tag F n b}
    {plan' : ∀ R : PacketRequest m n k b, PlannedPacketRequest C' R} {V' : PacketAvailability C' plan'}
    (atlas : C'.backgroundAtlas = C.backgroundAtlas) (base : V'.History → V.History)
    (growth : PacketRequest m n k b → ℝ)
    (requests : ∀ h, (V'.state h).request = (V.state (base h)).request)
    (fits : ∀ R Q : PacketRequest m n k b, OrdinaryRoomFits C' R Q → OrdinaryRoomFits C R Q)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V' U.rateConstant R)
    (certified : U.TransportCertificate (V' := V') base U.rateConstant growth R S)
    (Q : PacketRequest m n k b) (later : LaterRequestExtension R Q) (held : HeldDemandsKept R Q)
    (fit : OrdinaryRoomFits C' (R.withRoom Q.ordinary) Q) :
    BackgroundRoomFits C' (R.withRoom Q.ordinary) Q := by
  obtain ⟨⟨O, S₀, image, old⟩, _⟩ := certified
  obtain rfl := image.request_eq requests
  intro l sign α last added
  rw [atlas]
  apply U.certified_background_later O S₀ old Q later held (fits _ _ fit) l sign α last
  simpa only [NewBackgroundLabel, atlas] using added

#print axioms UniformForwardAnchorProduction.transport_certifiedBackground
#print axioms UniformForwardAnchorProduction.transport_certifiedBackground_later

end Hilbert16.Blueprint
