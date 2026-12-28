import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GeneratedSourceRequest
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardForgetFit
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRetention
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.GeneratedSourceGuardFit
import Hilbert16.OrdinaryPacketPackages.Pending.FrameSourcePreparationRetention
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Compose original-source refinement with the cut refinement. The original
source-preparation retention theorem puts BOTH O boxes in the new raw
source. The generated guarded fit then supplies the concrete cut kernel
with its exact old-source overlay and BOTH box inclusions.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- The concrete generated source cut retains both prescribed input boxes. -/
theorem framePolyGeneratedSourceCut_keepsIn {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (K L O : PacketRequest m n k b)
    (hKL : K.Refines L)
    (hfit : OrdinaryRoomFits
      (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p)) (K.overlay O) L)
    (hold : (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p K)).Refines O)
    (hsmall : O.ordinary.smaller ⊆ L.ordinary.smaller)
    (hlarge : O.ordinary.larger ⊆ L.ordinary.larger) :
    O.ordinary.smaller ⊆ (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p L)).ordinary.smaller ∧
      O.ordinary.larger ⊆ (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p L)).ordinary.larger := by
  have hprep := (frameContextSourceRequest_refines C (framePolyGeneratedSourceRequest A p K)).trans hold
  have hfitOld := frameContextBaseGuardCore_forgetFit _ _ (K.overlay O) L hfit
  have hsub := frameSourcePreparation_keepsIn A p K L O hKL hsmall hlarge hfitOld hprep
  have hg := framePolyGeneratedSource_rawGuardFit A p K L O hKL hfit hprep
  exact frameContextSourceRequest_keepsIn C (framePolyGeneratedSourceRequest A p K)
    (framePolyGeneratedSourceRequest A p L) O hold hg hsub.1 hsub.2

end Hilbert16.FramePolynomial
