import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.GeneratedSourceRequest
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardForgetFit
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.FitTools
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.CutRetention
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceFit
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.PolynomialCutRefines
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportAlgebra
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.Retest.FormalArray
/-! # Room transport through polynomial library extensions

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.FramePolynomial.NativeFiniteRooms
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The guarded polynomial source retains the two input boxes and fits
the complete context source, including the newly generated requirements. -/
theorem roomTransport_jointCut (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ) :
    RoomTransport C (fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)) := by
  let E := frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p)
  obtain ⟨Y, _, _, _, _, hy⟩ :=
    frameContextPayloadLists_exists E C ItemDomainLists.empty ItemDomainLists.empty
  refine ⟨Y, ?_⟩
  intro K L O hold hroom hreq hpay
  have hf : OrdinaryRoomFits E (K.overlay O) L := by
    refine ⟨?_, hreq, ?_⟩
    · intro sign α hα hnew
      exact hpay _ (hy K L _ (label_base E sign α hα hnew))
    · intro U hnew
      exact hpay U (hy K L U (item_base E hnew))
  have hgen := (generatedCut_refines_jointCut A p G G₀ K).trans hold
  have hkept := payloadGeneratedSourceCut_keepsIn A p K L O hf hgen
    (by rw [hroom.1]) (by rw [hroom.2])
  have hfit := payloadSourcePreparation_roomFit A p K L O
    (frameContextBaseGuardCore_forgetFit _ _ _ _ hf)
    ((frameContextSourceRequest_refines C _).trans hgen)
  refine ⟨?_, ?_, hfit⟩
  · rw [← hroom.1]
    exact hkept.1
  · rw [← hroom.2]
    exact hkept.2

theorem finitePolynomials_extends (A : PacketTuple C s) (r : ℕ) :
    ∀ (f : PacketRequest m n k b → PacketRequest m n k b)
      (p : Fin r → PacketPolynomial s)
      (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
      (R : PacketRequest m n k b),
      (f R).Refines (frameFinitePolynomialLibraryPreparation A r f p G G₀ R) := by
  induction r with
  | zero => intros; exact PacketRequest.refines_refl _
  | succ r ih =>
    intro f p G G₀ R
    exact (ih f (fun j => p j.castSucc) G G₀ R).trans
      (OwningSymbols.unionReq_refines_left _ _)

/-- Every polynomial prefix retains both its old branch and its complete
source branch, using the same fixed guard lists at subsequent requests. -/
theorem roomTransport_finitePolynomials (A : PacketTuple C s) (r : ℕ) :
    ∀ (f : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (f R)) (p : Fin r → PacketPolynomial s)
      (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ),
      RoomTransport C f → RoomTransport C (frameFinitePolynomialLibraryPreparation A r f p G G₀) := by
  induction r with
  | zero => intros; assumption
  | succ r ih =>
    intro f refines p G G₀ hf
    let preparedPrefix := frameFinitePolynomialLibraryPreparation A r f (fun j => p j.castSucc) G G₀
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A (p (Fin.last r)) G G₀ R)
    have hp : RoomTransport C preparedPrefix := ih f refines _ G G₀ hf
    have hr : ∀ R : PacketRequest m n k b, R.Refines (preparedPrefix R) := fun R =>
      (refines R).trans (finitePolynomials_extends A r f _ G G₀ R)
    exact RoomTransport.union preparedPrefix (fun R => preparedPrefix (Q R)) hp
      (RoomTransport.comp preparedPrefix Q hr (jointCut_refines A (p (Fin.last r)) G G₀) hp
        (roomTransport_jointCut A (p (Fin.last r)) G G₀)
        (preparationDomainPullbacks_canonicalPolynomial A (p (Fin.last r)) G G₀))

end Hilbert16.RawPackets.ResidualNormalization
