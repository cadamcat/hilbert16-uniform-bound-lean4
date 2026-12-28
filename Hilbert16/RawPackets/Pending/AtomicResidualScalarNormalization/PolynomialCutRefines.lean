import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GeneratedSourceRequest
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalPreparationDomains
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardForgetFit
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.CutRetention
import Hilbert16.FramePolynomial.Pending.SourceItemForgetFit
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Refinements of guarded polynomial cuts

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The extra numerical side weight makes no additional context room cut. -/
theorem generatedCut_refines_jointCut (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) :
    (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p R)).Refines
      (frameContextSourceRequest C (frameJointRequest A p G G₀ R)) := by
  exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_max_left _ _,
    fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
    Subset.rfl, Subset.rfl, fun _ h => h⟩

theorem jointCut_refines (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) :
    R.Refines (frameContextSourceRequest C (frameJointRequest A p G G₀ R)) :=
  (((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p _)).trans
    (frameJointRequest_refines_source A p G G₀ R)).trans
    (frameContextSourceRequest_refines C _)

theorem payload_forgetFit (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (framePolyPayloadCore A p Z) (K.overlay O) L) :
    OrdinaryRoomFits (framePolyCore A p) (K.overlay O) L := by
  have h₁ := frameSourceItemCore_forgetFit _ _ _ hfit
  have h₂ := frameContextBaseGuardCore_forgetFit _ _ _ _ h₁
  have h₃ := frameSourceItemCore_forgetFit _ _ _ h₂
  exact frameContextBaseGuardCore_forgetFit _ _ _ _ h₃

end Hilbert16.RawPackets.ResidualNormalization
