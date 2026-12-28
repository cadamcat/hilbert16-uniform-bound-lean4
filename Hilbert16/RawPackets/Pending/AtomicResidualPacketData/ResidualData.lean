import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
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
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalPreparationDomains
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardForgetFit
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.GeneratedSourceCutRetention
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.FramePolynomial.Pending.SourceItemForgetFit
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.FrameSourcePreparationRoomFit
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.PreparationFits
import Hilbert16.Retest.FormalArray
/-! # Joint guards and complete residual data

Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AtomicResidualPacketData
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FramePolynomial
  Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem payload_forgetFit {C : PacketCore Tag F n b}
    (B : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (framePolyPayloadCore B p Z) (K.overlay O) L) :
    OrdinaryRoomFits (framePolyCore B p) (K.overlay O) L := by
  have h₁ := frameSourceItemCore_forgetFit _ _ _ hfit
  have h₂ := frameContextBaseGuardCore_forgetFit _ _ _ _ h₁
  have h₃ := frameSourceItemCore_forgetFit _ _ _ h₂
  exact frameContextBaseGuardCore_forgetFit _ _ _ _ h₃

private theorem residual_laterFit_exists (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (domains : PreparationDomainPullbacks C prepare)
    (fits : GuardedPreparationFits C prepare)
    (keeps : NativeFiniteRooms.KeepsRooms C prepare)
    (B : PacketTuple C s) (p : PacketPolynomial s)
    (growth : Fin s → PacketRequest m n k b → ℝ)
    (growth₀ : PacketRequest m n k b → ℝ) :
    ∃ Z : ItemDomainLists m n b,
      FramePolyPayloadLaterFit prepare B p Z growth growth₀ ∧
      ∀ (K N : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        let Q := fun R => frameContextSourceRequest C (frameJointRequest B p growth growth₀ R)
        PacketRequest.NewBaseItemDomain C ItemDomainLists.empty
          (prepare (Q K)) (prepare (Q N)) U →
        PacketRequest.NewBaseItemDomain C Z K N U := by
  obtain ⟨Yd, hYd⟩ := domains ItemDomainLists.empty
  obtain ⟨Yf, hYf⟩ := fits
  obtain ⟨Yk, hYk⟩ := keeps
  obtain ⟨Ydf, _, _, _, hD, hF⟩ := frameContextPayloadLists_exists C C Yd Yf
  obtain ⟨Y, _, _, _, hDF, hK⟩ := frameContextPayloadLists_exists C C Ydf Yk
  obtain ⟨Z, hZ⟩ := frameCanonicalPreparationDomains_exists B p Y
  let Q := fun R => frameContextSourceRequest C (frameJointRequest B p growth growth₀ R)
  have fullFit : ∀ (K L O : PacketRequest m n k b), K.Refines L →
      (prepare (Q K)).Refines O →
      OrdinaryRoomFits (framePolyPayloadCore B p Z) (K.overlay O) L →
      OrdinaryRoomFits C O (prepare (Q L)) := by
    intro K L O hKL hPO hfit
    have hrawOld : (framePolyGeneratedSourceRequest B p K).Refines O :=
      (frameJointRequest_refines_background B p growth growth₀ K).trans
        ((frameContextSourceRequest_refines C _).trans ((refines (Q K)).trans hPO))
    have hraw := frameSourcePreparation_roomFit B p K L O hKL
      (payload_forgetFit B p Z K L O hfit) hrawOld
    exact hYf (Q K) (Q L) O hPO hraw.2.1 (by
      intro U hU
      exact framePolyPayloadCore_fit_pays B p Z K L O hfit U
        (hZ growth growth₀ K L U (hDF (Q K) (Q L) U (hF (Q K) (Q L) U hU))))
  refine ⟨Z, ?_, ?_⟩
  · dsimp only [FramePolyPayloadLaterFit]
    intro K O R' hKO hPO hext hfit
    let target := O.withRoom R'.ordinary
    have hR's : R'.ordinary.smaller ⊆ O.ordinary.smaller :=
      hext.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hR'l : R'.ordinary.larger ⊆ O.ordinary.larger :=
      hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hOt : O.Refines target :=
      ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
        fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
        hR's, hR'l, fun _ h => h⟩
    have hcutO : (Q K).Refines O := (refines (Q K)).trans hPO
    have hgenO : (frameContextSourceRequest C (framePolyGeneratedSourceRequest B p K)).Refines O := by
      rcases hcutO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hback, hs, hg, hr⟩
      refine ⟨hl, hj, hd, hu, ?_, he, ht, hn, hjet, hTaylor, hback, hs, hg, hr⟩
      change K.minimumSideWeight ≤ O.minimumSideWeight
      exact hKO.2.2.2.2.1
    have hKR : K.Refines R' :=
      (frameOverlay_refines_of (PacketRequest.refines_refl K) hKO).trans hext.1
    have hfitTarget : OrdinaryRoomFits (framePolyPayloadCore B p Z) (K.overlay target) R' := hfit
    have hfitBase := frameSourceItemCore_forgetFit
      (frameContextBaseGuardCore (framePolyCore B p) (framePolyInitialSourceDomains B p))
      (K.overlay target) R' (frameContextBaseGuardCore_forgetFit _ _ _ _
        (frameSourceItemCore_forgetFit _ _ _ hfitTarget))
    have hretained := framePolyGeneratedSourceCut_keepsIn B p K R' target hKR
      hfitBase (hgenO.trans hOt) Subset.rfl Subset.rfl
    have hret : R'.ordinary.smaller ⊆ (Q R').ordinary.smaller ∧
        R'.ordinary.larger ⊆ (Q R').ordinary.larger := hretained
    have hnewRef : R'.Refines (Q R') :=
      (((polyTransitionClosure_refines B p R').trans
        (polyOrdinarySourceRequest_refines B p (polyTransitionClosure B p R'))).trans
        (frameJointRequest_refines_source B p growth growth₀ R')).trans
        (frameContextSourceRequest_refines C _)
    rcases hnewRef with ⟨_, _, _, _, _, _, _, _, _, _, _, hnewS, hnewL, _⟩
    have hprepOld := hPO
    rcases hprepOld with ⟨_, _, _, _, _, _, _, _, _, _, _, hprepS, hprepL, _⟩
    have hprepared := hYk (Q K) (Q R')
      (hnewS.trans (hR's.trans hprepS)) (hnewL.trans (hR'l.trans hprepL)) (by
        intro U hU
        apply (closure_mono hnewL).trans
        exact framePolyPayloadCore_fit_pays B p Z K R' target hfitTarget U
          (hZ growth growth₀ K R' U (hK (Q K) (Q R') U hU)))
    exact ⟨hret.1.trans hprepared.1, hret.2.trans hprepared.2,
      fullFit K R' target hKR (hPO.trans hOt) hfitTarget⟩
  · intro K N U Q' hU
    exact hZ growth growth₀ K N U
      (hDF (Q K) (Q N) U (hD (Q K) (Q N) U (hYd (Q K) (Q N) U hU)))

/-- Choose one payload's guards together with complete packet data. The
regime is the original inherited regime on that same payload; the fixed
guards also capture the original preparation's actual generated domains.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:838–879. -/
theorem guardedResidualData_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (domains : PreparationDomainPullbacks C prepare)
    (fits : GuardedPreparationFits C prepare)
    (keeps : NativeFiniteRooms.KeepsRooms C prepare)
    (B : PacketTuple C s) (index : Fin s → ι)
    (hindex : ∀ i, (W (index i)).core = B.core i) (p : PacketPolynomial s) :
    ∃ (Z : ItemDomainLists m n b) (data : PacketData (framePolyPayloadCore B p Z)),
      data.regime = framePolyPayloadRegime D B p Z ∧
      ∀ (K N : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        let Q := fun R => frameContextSourceRequest C
          (frameJointRequest B p (fun i => L.growthBound (index i)) L.contextGrowthBound R)
        PacketRequest.NewBaseItemDomain C ItemDomainLists.empty
          (prepare (Q K)) (prepare (Q N)) U → PacketRequest.NewBaseItemDomain C Z K N U := by
  obtain ⟨Z, hfit, hcapture⟩ := residual_laterFit_exists C prepare refines domains fits keeps B p
    (fun i => L.growthBound (index i)) L.contextGrowthBound
  let data := framePolyCutPayloadData D hstates Src prepare refines W L prepareWords B index hindex p Z hfit
  exact ⟨Z, data, rfl, hcapture⟩

end Hilbert16.RawPackets.AtomicResidualPacketData
