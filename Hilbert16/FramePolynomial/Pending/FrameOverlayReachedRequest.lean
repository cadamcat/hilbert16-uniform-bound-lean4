import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.LaterSourceRequest
import Hilbert16.FramePolynomial.Pending.FrameOverlayLaterStep
import Hilbert16.FramePolynomial.Plan
import Hilbert16.Retest.FormalArray
/-! # Compatibility of reached frame requests

Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The reached source supplies the numerical controls and new ordinary
requirements of the output overlay. Its finite output demands remain those
of the prescribed later request, so the given output room fit pays their
label and item domains. The source and output cores may differ.
The collar window and backstep use the same reached request and shift.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
theorem frameOverlay_reached_request
    (C : PacketCore Tag F n b) (C' : PacketCore Tag' F n b)
    {S O R' B O₁ : PacketRequest m n k b}
    (hext : LaterRequestExtension (S.frameOverlay O) R')
    (hRJ : R'.Refines (frameLaterSourceRequest O R' B))
    (hJO₁ : (frameLaterSourceRequest O R' B).Refines O₁)
    (hOO₁ : LaterRequestExtension O O₁)
    (hfit : OrdinaryRoomFits C ((S.frameOverlay O).withRoom R'.ordinary) R')
    (hsource : OrdinaryRoomFits C'
      (O.withRoom (frameLaterSourceRequest O R' B).ordinary) O₁)
    (hjoins : O₁.retainedJoins = R'.retainedJoins)
    (hcollar : (frameLaterSourceRequest O R' B).collarWindowConstant ≤ O₁.collarWindowConstant)
    (minShift : ℝ) (hback : O₁.backstep ≤ O.backstep + minShift) :
    R'.Refines (R'.frameOverlay O₁) ∧
    LaterRequestExtension (S.frameOverlay O) (R'.frameOverlay O₁) ∧
    OrdinaryRoomFits C ((S.frameOverlay O).withRoom R'.ordinary) (R'.frameOverlay O₁) ∧
    (R'.frameOverlay O₁).retainedJoins = R'.retainedJoins ∧
    R'.collarWindowConstant ≤ (R'.frameOverlay O₁).collarWindowConstant ∧
    (R'.frameOverlay O₁).backstep ≤ (S.frameOverlay O).backstep + minShift := by
  refine ⟨frameOverlay_refines_of (PacketRequest.refines_refl R') (hRJ.trans hJO₁),
    frameOverlay_later_step hext hOO₁ (PacketRequest.refines_refl R') rfl (fun _ ht _ => ht),
    ⟨hfit.1, hsource.2.1, hfit.2.2⟩, hjoins, ?_, hback⟩
  exact ((le_max_left R'.collarWindowConstant B.collarWindowConstant).trans
    (le_max_right O.collarWindowConstant _)).trans hcollar

end Hilbert16.FramePolynomial
