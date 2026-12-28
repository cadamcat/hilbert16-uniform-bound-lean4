import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GeneratedSourceRequest
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalPreparationDomains
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardForgetFit
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.CutRetention
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEndpointRooms.SourceFit
import Hilbert16.FramePolynomial.Pending.SourceItemForgetFit
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.PolynomialCutRefines
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.PolynomialRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.Retest.FormalArray
/-! # Complete polynomial data on guarded retained preparations

Source: 03-separation.tex:91–112,1335–1354;
04-calculus.tex:46–77,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Choose finite guards before any working request. The same guards pay
the stored preparation's later fits on the entire actual later room. -/
theorem polynomialLaterFit_exists
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) (ht : RoomTransport C prepare)
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ) :
    ∃ Z : ItemDomainLists m n b, FramePolyPayloadLaterFit prepare A p Z G G₀ := by
  obtain ⟨Y, ht⟩ := ht
  obtain ⟨Z, hZ⟩ := frameCanonicalPreparationDomains_exists A p Y
  refine ⟨Z, ?_⟩
  intro K O R' hKO hPO hext hfit
  let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)
  let target := O.withRoom R'.ordinary
  have hRs : R'.ordinary.smaller ⊆ O.ordinary.smaller := refines_smaller (K := K.frameOverlay O) (L := R') hext.1
  have hRl : R'.ordinary.larger ⊆ O.ordinary.larger := refines_larger (K := K.frameOverlay O) (L := R') hext.1
  have hOt : O.Refines target :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
      fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
      hRs, hRl, fun _ h => h⟩
  have hcutO : (Q K).Refines O := (refines (Q K)).trans hPO
  have hgenO : (frameContextSourceRequest C (framePolyGeneratedSourceRequest A p K)).Refines O :=
    (generatedCut_refines_jointCut A p G G₀ K).trans hcutO
  have hfitTarget : OrdinaryRoomFits (framePolyPayloadCore A p Z) (K.overlay target) R' := hfit
  have hfitBase := frameSourceItemCore_forgetFit
    (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p))
    (K.overlay target) R' (frameContextBaseGuardCore_forgetFit _ _ _ _
      (frameSourceItemCore_forgetFit _ _ _ hfitTarget))
  have hret : R'.ordinary.smaller ⊆ (Q R').ordinary.smaller ∧
      R'.ordinary.larger ⊆ (Q R').ordinary.larger :=
    payloadGeneratedSourceCut_keepsIn A p K R' target hfitBase (hgenO.trans hOt)
      Subset.rfl Subset.rfl
  have hQref := jointCut_refines A p G G₀ R'
  have hroom : target.ordinary.smaller = (Q R').ordinary.smaller ∧
      target.ordinary.larger = (Q R').ordinary.larger :=
    ⟨Subset.antisymm hret.1 (refines_smaller (K := R') (L := Q R') hQref),
      Subset.antisymm hret.2 (refines_larger (K := R') (L := Q R') hQref)⟩
  have hsource : OrdinaryRoomFits C target (Q R') :=
    payloadSourcePreparation_roomFit A p K R' target
      (payload_forgetFit A p Z K R' target hfitTarget)
      ((frameContextSourceRequest_refines C _).trans (hgenO.trans hOt))
  have hfinal := ht (Q K) (Q R') target (hPO.trans hOt) hroom hsource.2.1 (by
    intro U hu
    exact framePolyPayloadCore_fit_pays A p Z K R' target hfitTarget U (hZ G G₀ K R' U hu))
  exact ⟨hret.1.trans hfinal.1, hret.2.trans hfinal.2.1, hfinal.2.2⟩

end Hilbert16.RawPackets.ResidualNormalization
