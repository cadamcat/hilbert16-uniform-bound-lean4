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
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRetention
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.GeneratedContextGuardFit
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceFit
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceRetention
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}


/-- Original-pair guarded fit supplies the exact raw guard fit of the generated sources. -/
theorem payloadGeneratedSource_rawGuardFit {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits
      (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p)) (K.overlay O) L)
    (hprep : (framePolyGeneratedSourceRequest A p K).Refines O) :
    OrdinaryRoomFits (frameContextCutCore C) ((framePolyGeneratedSourceRequest A p K).overlay O) (framePolyGeneratedSourceRequest A p L) := by
  have hraw : OrdinaryRoomFits C ((framePolyGeneratedSourceRequest A p K).overlay O)
      (framePolyGeneratedSourceRequest A p L) :=
    payloadSourcePreparation_roomFit A p K L ((framePolyGeneratedSourceRequest A p K).overlay O)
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

/-- A guarded polynomial source cut retains both prescribed boxes without
an ordering assumption on the numerical source controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
theorem payloadGeneratedSourceCut_keepsIn {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits
      (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p)) (K.overlay O) L)
    (hold : (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p K)).Refines O)
    (hsmall : O.ordinary.smaller ⊆ L.ordinary.smaller)
    (hlarge : O.ordinary.larger ⊆ L.ordinary.larger) :
    O.ordinary.smaller ⊆ (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p L)).ordinary.smaller ∧
      O.ordinary.larger ⊆ (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p L)).ordinary.larger := by
  have hprep := (frameContextSourceRequest_refines C (framePolyGeneratedSourceRequest A p K)).trans hold
  have hfitOld := frameContextBaseGuardCore_forgetFit _ _ (K.overlay O) L hfit
  have hsub := payloadSourcePreparation_keepsIn A p K L O hsmall hlarge hfitOld hprep
  have hg := payloadGeneratedSource_rawGuardFit A p K L O hfit hprep
  exact frameContextSourceRequest_keepsIn C (framePolyGeneratedSourceRequest A p K)
    (framePolyGeneratedSourceRequest A p L) O hold hg hsub.1 hsub.2

end Hilbert16.FramePolynomial
