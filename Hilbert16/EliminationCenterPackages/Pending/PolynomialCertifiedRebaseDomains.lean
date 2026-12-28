import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.ImageValues
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Requests
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Successor
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Adapter
/-! # Angular domain inclusion for certified polynomial rebases -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PacketCalculus.PolyForwardFamilies

/-- Polynomial rebases retain angular domain inclusion from their actual
certified base families. Source: 03-separation.tex:91–112;
04-calculus.tex:46–77,245–313.

Read the retained base-family certificate on the ordinary polynomial
availability, and apply the supplied rebase selector at its prepared request.
Lift the resulting family with its supplied growth and source certificate.
The history image identifies the parent rooms, so the base domain inclusion
survives weakening and transfer to the captured availability. -/
theorem polynomialData_certifiedFamilyRebaseDomains
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (maps : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (source : CertifiedFamilyRebaseDomains D.uniform_forward_anchors) :
    CertifiedFamilyRebaseDomains
      (polyOrdinaryPacketData A maps p D reads).uniform_forward_anchors := by
  intro R S hcert R' hext held hvals hfits _
  let S₀ := SourceDemand.toOrdinary A maps p D reads S
  have hcert₀ := SourceDemand.certified_toOrdinary A maps p D reads hcert
  let V := D.availability
  let M := map (A := A) (evalMap := maps) (p := p)
  obtain ⟨⟨Y, S_base, himage, hc⟩, _⟩ := hcert₀
  let h₀ : PolyHistory A maps p D := S₀.history 0
  let K := h₀.request
  have hbase₀ : h₀.baseHistory = S_base.history 0 := himage.1 0
  have hY : (V.state h₀.baseHistory).request = Y := by rw [hbase₀]; exact S_base.request 0
  have hR : R = (polyDemand A maps p D K).overlay Y := by
    have h := S₀.request 0
    change (polyDemand A maps p D K).overlay (V.state h₀.baseHistory).request = R at h
    rw [hY] at h
    exact h.symm
  have hPKraised : (M.prepare (polyDemand A maps p D K)).Refines Y := by
    have h := h₀.prep_refines
    rw [hY] at h
    exact h
  have hPK : (M.prepare K).Refines Y :=
    (M.prepare_growthExtension K _ (polyDemand_growthExtension K)).refines.trans hPKraised
  have hKY : K.Refines Y := (M.refines K).trans hPK
  have hKR : K.Refines R := by
    rw [hR]
    exact PacketRequest.overlay_refines_left (polyDemand_refines K) ((M.refines _).trans hPKraised)
  have hKR' : K.Refines R' := hKR.trans hext.1
  have zeros' : ListsFixedZeros C R' := h₀.zeros.mono hKR'
  have hs : R'.ordinary.smaller ⊆ Y.ordinary.smaller := by
    have h := hext.1.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hR] at h
    exact h
  have hl : R'.ordinary.larger ⊆ Y.ordinary.larger := by
    have h := hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hR] at h
    exact h
  have hPO : (M.prepare K).Refines (Y.withRoom R'.ordinary) := refines_withRoom hPK _ hs hl
  have hfitK : OrdinaryRoomFits (polyOrdinaryTerminalCore A p)
      (K.overlay (Y.withRoom R'.ordinary)) R' := by
    rw [hR] at hfits
    exact hfits
  have hkept := M.prepare_keepsIn K R' (Y.withRoom R'.ordinary) hKR'
    Set.Subset.rfl Set.Subset.rfl hfitK hPO
  have hfitPrep : OrdinaryRoomFits C (Y.withRoom R'.ordinary) (M.prepare R') :=
    M.prepare_roomFit.prepare_roomFits K R' _ hKR' hfitK hPO
  let J := joinWithRoomFull Y (M.prepare R') R' R'.ordinary
  let B := J.raiseSideWeight (polyDemandRaise A maps p D R')
  have hprepJ : (M.prepare R').Refines J :=
    joinWithRoomFull_refines_right Y (M.prepare R') R' R'.ordinary hkept.1 hkept.2
  have hPB : (M.prepare (polyDemand A maps p D R')).Refines B := by
    rw [polyDemandPrep_eq]
    exact PacketRequest.Refines.raiseSideWeight hprepJ _
  have hbaseext : LaterRequestExtension Y B := by
    have hctrl : R.NumericalControlsSame Y := by rw [hR]; exact PacketRequest.overlay_controls _ _
    have kept : Y.KeepsJoinedTransitions (M.prepare R') := by
      rw [hR] at hext
      exact (M.prepare_transitions R' K).keeps (P := K.overlay Y) (P' := R') hext.2.2.2.2.2.2 Finset.Subset.rfl
        hPK.2.2.2.2.2.2.1
    have h₁ := later_join_loose R'.ordinary hctrl (M.controlsLoose R') hext hs hl kept
    exact ⟨h₁.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines, h₁.2⟩
  have hfitJ : OrdinaryRoomFits C (Y.withRoom R'.ordinary) J :=
    roomFits_joinWithRoomFull_of_prep R'.ordinary hfitPrep hfits (by rw [hR]; rfl)
  have hfitB : OrdinaryRoomFits C (Y.withRoom B.ordinary) B := hfitJ
  have heldB : HeldDemandsKept Y B :=
    later_source_held (D := D) reads R'.ordinary _ hPKraised h₀.zeros (by rw [hR] at held; exact held)
  have hbackgroundB : BackgroundRoomFits C (Y.withRoom B.ordinary) B :=
    D.uniform_forward_anchors.certified_background_later Y S_base hc B hbaseext heldB hfitB
  have hvalsB : ∀ q sign (j : Fin m) z,
      z ∈ ((S_base.family.test q).geometry.room sign j).domain →
      (S_base.family.test q).ordinary.value z ∈ B.ordinary.larger :=
    fun q sign j z hz => image_values reads S₀ S_base himage hvals q sign j z hz
  obtain ⟨Y', href_base, hext_base, hfit_base, hjoins_base, hcollar_base, minShift,
    hminShift, hback_base, hshift_base⟩ :=
    source Y S_base hc B hbaseext heldB hvalsB hfitB hbackgroundB
  let R'' := (polyDemand A maps p D R').overlay Y'
  have hPY' : (M.prepare (polyDemand A maps p D R')).Refines Y' := hPB.trans href_base
  have hR'Y' : R'.Refines Y' :=
    (polyDemand_refines R').trans ((M.refines _).trans hPY')
  have href : R'.Refines R'' :=
    PacketRequest.overlay_refines_left (polyDemand_refines R') ((M.refines _).trans hPY')
  have hext_out : LaterRequestExtension R R'' :=
    laterRequestExtension_overlay_out (polyDemand A maps p D) K Y R R' Y'
      hR hext hext_base href (fun _ ht _ => ht)
  have hfit_out : OrdinaryRoomFits (polyOrdinaryTerminalCore A p) (R.withRoom R'.ordinary) R'' :=
    output_fit (show R = K.overlay Y from hR) hfits hfit_base
  have hjoins : Y'.retainedJoins = R'.retainedJoins :=
    hjoins_base.trans (M.controlsLoose R').retainedJoins
  have hcollar : R'.collarWindowConstant ≤ R''.collarWindowConstant := by
    change R'.collarWindowConstant ≤ Y'.collarWindowConstant
    rw [← (M.controlsLoose R').collarWindowConstant]
    exact hcollar_base
  have hback : R''.backstep ≤ R.backstep + minShift := by
    change Y'.backstep ≤ R.backstep + minShift
    rw [hR]
    exact hback_base
  refine ⟨R'', href, hext_out, hfit_out, hjoins, hcollar, minShift, hminShift, hback, ?_⟩
  intro shift hshift
  obtain ⟨S'_base, he, hf, hsucc, hexpr, hclock, hphase, hc', hg', hdomains⟩ :=
    hshift_base shift hshift
  let S' := family reads zeros' hPY' hPB hjoins S'_base hg'
  have weak := PacketRequest.overlay_refines_right ((M.refines _).trans hPY')
  have phase : UniformHorizontalPhase S'.family := by
    obtain ⟨c, U, paid⟩ := hphase
    exact ⟨c, U, fun i sign j z hz => paid i sign j z
      ((S'_base.family.test i).weaken_domain_subset weak hz)⟩
  refine ⟨SourceDemand.toCaptured A maps p D reads S', exactFamily reads zeros' hPY' hPB hjoins S'_base hg' he,
    startFloor reads zeros' hPY' hPB hjoins S'_base hg' hf,
    successor reads shift S_base S₀ himage hR zeros' hPY' hPB hjoins S'_base hg' hsucc,
    ?_, hclock, phase,
    SourceDemand.capturedCertified_toCaptured A maps p D reads
      (certificate reads zeros' hPY' hPB hjoins S'_base hg' hc'),
    growthAt reads zeros' hPY' hPB hjoins S'_base hg' (polyDemand_growthExtension R'), ?_⟩
  · intro e he
    obtain ⟨t, ht, het⟩ := himage.2.2 e he
    obtain ⟨u, hu, htu⟩ := hexpr t ht
    exact ⟨u, hu, het.trans htu⟩
  · intro i sign j z hz
    have hz_base : z ∈ ((S'_base.family.test i).geometry.room sign j).domain :=
      (S'_base.family.test i).weaken_domain_subset weak hz
    have hz_old := hdomains i sign j hz_base
    let V' := polyOrdinaryAvailability A maps p D reads
    let hi : V'.History := S₀.history i
    have hbase_eq : hi.baseHistory = S_base.history i := himage.1 i
    have hmem1 : z ∈ (((V.state (S_base.history i)).family.test ()).geometry.room sign j).domain :=
      selectedRoomDomain_mem_of_heq (S_base.request i) (S_base.tests i) sign j z hz_old
    have hstate_test : (V'.state hi).family.test () =
        ((V.state hi.baseHistory).family.test ()).weaken
          (PacketRequest.overlay_refines_right ((M.refines _).trans hi.prep_refines)) := rfl
    have hmem2 : z ∈ (((V'.state hi).family.test ()).geometry.room sign j).domain := by
      rw [hstate_test, ((V.state hi.baseHistory).family.test ()).weaken_room_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines _).trans hi.prep_refines)) rfl sign j,
        hbase_eq]
      exact hmem1
    exact selectedRoomDomain_mem_of_heq (S₀.request i).symm (S₀.tests i).symm sign j z hmem2

end Hilbert16.EliminationCenterPackages
