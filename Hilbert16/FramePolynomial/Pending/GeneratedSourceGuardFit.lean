import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GeneratedSourceRequest
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardForgetFit
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.GeneratedContextGuardFit
import Hilbert16.OrdinaryPacketPackages.Pending.FrameSourcePreparationRoomFit
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Forget the appended guards and apply the original source-preparation
room-fit theorem at old-source overlay O; overlay absorption is literal.
For every new raw domain use its supplied fit. For every appended guard
use the actual generated-domain guard charge of the SAME original source.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- Original-pair guarded fit supplies the exact raw guard fit of the generated sources. -/
theorem framePolyGeneratedSource_rawGuardFit {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (K L O : PacketRequest m n k b)
    (hKL : K.Refines L)
    (hfit : OrdinaryRoomFits
      (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p)) (K.overlay O) L)
    (hprep : (framePolyGeneratedSourceRequest A p K).Refines O) :
    OrdinaryRoomFits (frameContextCutCore C) ((framePolyGeneratedSourceRequest A p K).overlay O) (framePolyGeneratedSourceRequest A p L) := by
  have hraw : OrdinaryRoomFits C ((framePolyGeneratedSourceRequest A p K).overlay O)
      (framePolyGeneratedSourceRequest A p L) :=
    frameSourcePreparation_roomFit A p K L ((framePolyGeneratedSourceRequest A p K).overlay O) hKL
      (frameContextBaseGuardCore_forgetFit (framePolyCore A p) (framePolyInitialSourceDomains A p)
        (K.overlay O) L hfit)
      (PacketRequest.overlay_refines_left (PacketRequest.refines_refl _) hprep)
  refine ⟨hraw.1, hraw.2.1, ?_⟩
  intro U hU
  rcases hU with ⟨t, htL, htK, hU⟩ | ⟨x, hxL, hxK, hU⟩ | ⟨u, huL, huK, hU⟩
  · rcases List.mem_append.mp hU with hU | hU
    · exact hraw.2.2 U (Or.inl ⟨t, htL, htK, hU⟩)
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      exact framePolyGeneratedContextGuard_fit A p K L O hfit V (Or.inl ⟨t, htL, htK, hV⟩)
  · rcases List.mem_append.mp hU with hU | hU
    · exact hraw.2.2 U (Or.inr (Or.inl ⟨x, hxL, hxK, hU⟩))
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      exact framePolyGeneratedContextGuard_fit A p K L O hfit V (Or.inr (Or.inl ⟨x, hxL, hxK, hV⟩))
  · rcases List.mem_append.mp hU with hU | hU
    · exact hraw.2.2 U (Or.inr (Or.inr ⟨u, huL, huK, hU⟩))
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      exact framePolyGeneratedContextGuard_fit A p K L O hfit V (Or.inr (Or.inr ⟨u, huL, huK, hV⟩))

end Hilbert16.FramePolynomial
