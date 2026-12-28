import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Data
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepSplit
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceRoomFit
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.Pending.OverlayTransportAnchors
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PreparationKeepsFittedRoomsOfSplit
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem PacketRequest.GrowthExtension.of_controlsSame_target
    {L R S : PacketRequest m n k b}
    (hL : L.GrowthExtension R) (hRS : R.Refines S) (hctrl : R.ControlsSame S) :
    L.GrowthExtension S := by
  refine ⟨hL.refines.trans hRS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hctrl.retainedJoins.symm.trans hL.retainedJoins
  · rw [← hctrl.derivatives]
    exact hL.derivatives
  · exact hctrl.maximumJoinEpsilon.symm.trans hL.maximumJoinEpsilon
  · exact hctrl.normalizations.symm.trans hL.normalizations
  · exact hctrl.jetOrder.symm.trans hL.jetOrder
  · exact hctrl.taylorOrder.symm.trans hL.taylorOrder
  · exact hctrl.backstep.symm.trans hL.backstep
  · exact hctrl.angularBufferPowers.symm.trans hL.angularBufferPowers
  · exact hctrl.safeIntervalLength.symm.trans hL.safeIntervalLength
  · exact hctrl.collarWindowConstant.symm.trans hL.collarWindowConstant

private theorem preparedGrowthExtension_of_src
    {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    {L R : PacketRequest m n k b} (hL : L.GrowthExtension R) :
    (M.prepare L).GrowthExtension (M.prepare (src R)) :=
  M.prepare_growthExtension L (src R)
    (PacketRequest.GrowthExtension.of_controlsSame_target hL (src_refines R)
      ((prep_controlsSame R).symm.trans (M.controlsSame (src R))))

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
private theorem test_overlay_room_domain
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ)
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) M.coverage)
      U.rateConstant R)
    (R_base : PacketRequest m n k b)
    (S_base : SelectedHistoryFamily V U.rateConstant R_base)
    (himage : S_base.ImageAlong OverlayHistory.baseHistory S)
    (hz : z ∈ ((S_base.family.test q).geometry.room sign j).domain) :
    z ∈ ((S.family.test q).geometry.room sign j).domain := by
  let V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons
    (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
      (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) M.coverage
  let hq : V'.History := S.history q
  have hbase_eq : hq.baseHistory = S_base.history q := himage.1 q
  have hmem1 : z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).domain :=
    selectedRoomDomain_mem_of_heq (S_base.request q) (S_base.tests q) sign j z hz
  have hstate_test : (V'.state hq).family.test () =
    ((V.state hq.baseHistory).family.test ()).weaken
      (hq.workingRequest_refines_base (fun R => M.refines (src R))) := rfl
  have hmem2 : z ∈ (((V'.state hq).family.test ()).geometry.room sign j).domain := by
    rw [hstate_test]
    rw [((V.state hq.baseHistory).family.test ()).weaken_room_of_backstep
        (hq.workingRequest_refines_base (fun R => M.refines (src R))) rfl, hbase_eq]
    exact hmem1
  exact selectedRoomDomain_mem_of_heq (S.request q).symm (S.tests q).symm sign j z hmem2

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem ofPreparedEvaluationMap_rebaseDomains_of_transport_of_fittedRooms
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (regime_Q : PacketRegimeWitness Q)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hkept : PreparationKeepsFittedRooms Q (fun R => M.prepare (src R)))
    (hroom : PreparationRoomOnly (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R)))
    (hdomains : CertifiedFamilyRebaseDomains U) :
    CertifiedFamilyRebaseDomains
      (PacketAvailability.ofPreparedEvaluationMap_uniformForwardAnchors_transport_of_fittedRooms
        V U regime_Q P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons
        boundsOfBase M.coverage hprep hkept hroom hsrc) := by
  intro R S hcert R' hext held hvals hfits _
  let V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons
    (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
      (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) M.coverage
  obtain ⟨⟨R_base, S_base, himage, hcert_base⟩, -⟩ := hcert
  let h₀ : V'.History := S.history 0
  let K := h₀.request
  have hbase₀_eq : h₀.baseHistory = S_base.history 0 := himage.1 0
  have hR_base : (V.state h₀.baseHistory).request = R_base := by
    rw [hbase₀_eq]
    exact S_base.request 0
  have hR : R = (src K).overlay R_base := by
    have h1 : (V'.state h₀).request = R := S.request 0
    have h2 : (V'.state h₀).request = (src K).overlay (V.state h₀.baseHistory).request := rfl
    rw [← h1, h2, hR_base]
  have hPK : (M.prepare (src K)).Refines R_base := by
    have h1 := h₀.prep_refines
    rw [hR_base] at h1
    exact h1
  have hjoins : R_base.retainedJoins = K.retainedJoins := by
    have h1 := h₀.joins_eq
    rw [hR_base] at h1
    exact h1
  let K'' := R'.withRoom K.ordinary
  let prepK'' := M.prepare (src K'')
  let O := R'.ordinary
  let R'_base := joinWithRoomFull R_base prepK'' R' O
  have hext_base : LaterRequestExtension R_base R'_base := by
    have hWQ : R.NumericalControlsSame R_base := by
      rw [hR]
      exact PacketRequest.overlay_controls (src K) R_base
    have hR'K'' : R'.ControlsSame K'' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hR'S' : R'.ControlsSame prepK'' := hR'K''.trans (prep_controlsSame K'').symm
    have hsmall : O.smaller ⊆ R_base.ordinary.smaller := by
      have h1 := hext.1.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : R.ordinary = R_base.ordinary := by rw [hR]; rfl
      rw [h2] at h1
      exact h1
    have hlarge : O.larger ⊆ R_base.ordinary.larger := by
      have h1 := hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : R.ordinary = R_base.ordinary := by rw [hR]; rfl
      rw [h2] at h1
      exact h1
    refine laterRequestExtension_joinWithRoomFull O hWQ hR'S' hext hsmall hlarge ?_
    intro t ht hj
    obtain ⟨u, hu, eq, use⟩ := M.prepare_transitions (src K'') (src K) t ht
    rw [hR] at hext
    have held : u.band ∈ R_base.retainedJoins := eq.symm ▸ hj
    have previous := src_transitions K'' u hu (hext.1.2.1 held)
    exact hPK.2.2.2.2.2.2.1 t (use (hext.2.2.2.2.2.2 u previous held))
  have hvals_base : ∀ q sign (j : Fin m) z, z ∈ ((S_base.family.test q).geometry.room sign j).domain →
      (S_base.family.test q).ordinary.value z ∈ R'_base.ordinary.larger := by
    intro q sign j z hz
    change (S_base.family.test q).ordinary.value z ∈ O.larger
    exact test_overlay_values V U P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons boundsOfBase M.coverage
      q sign j z R S R_base S_base himage R' hvals hz
  have hK_ref_K'' : K.Refines K'' :=
    k_refines_k_double_prime M src src_refines prep_controlsSame K R_base R R' hPK hjoins hR hext
  have hPO : (M.prepare (src K)).Refines (R_base.withRoom O) :=
    prep_refines_withRoom M src K R_base R R' hPK hR hext
  have hfit_K_K'' : OrdinaryRoomFits Q (K.overlay (R_base.withRoom O)) K'' :=
    roomFits_K_K_double_prime M src hsrc K R_base R R' hR hPO hfits
  have hprep_roomFits : OrdinaryRoomFits C (R_base.withRoom O) prepK'' :=
    hprep.prepare_roomFits K K'' (R_base.withRoom O) hK_ref_K'' hfit_K_K'' hPO
  have hfits_base : OrdinaryRoomFits C (R_base.withRoom R'_base.ordinary) R'_base := by
    change OrdinaryRoomFits C (R_base.withRoom O) (joinWithRoomFull R_base prepK'' R' O)
    have hreq_eq : R_base.ordinaryDomainRequirements = R.ordinaryDomainRequirements := by rw [hR]; rfl
    exact roomFits_joinWithRoomFull_of_prep O hprep_roomFits hfits hreq_eq
  have hheld_base : HeldDemandsKept R_base R'_base :=
    heldDemandsKept_joinWithRoomFull M src V prep_controlsSame origins hroom h₀ hR_base hR hext held
  have hbackground_base : BackgroundRoomFits C (R_base.withRoom R'_base.ordinary) R'_base :=
    U.certified_background_later R_base S_base hcert_base R'_base hext_base hheld_base hfits_base
  obtain ⟨R''_base, href_base, hext''_base, hfits''_base, hjoins_base, hcollar_base, minShift, hminShift, hback_base, hshift_base⟩ :=
    hdomains R_base S_base hcert_base R'_base hext_base hheld_base hvals_base hfits_base hbackground_base
  let R'' := (src K'').overlay R''_base
  have href_out : R'.Refines R'' :=
    test_R'_refines_overlay_full M src src_refines prep_controlsSame K R' R_base R''_base href_base
  have hext_out : LaterRequestExtension R R'' :=
    laterRequestExtension_overlay_out src K R_base R R' R''_base hR hext hext''_base href_out (src_transitions K'')
  have hprep_ref : prepK''.Refines (joinWithRoomFull R_base prepK'' R' R'.ordinary) :=
    prep_k_double_prime_refines_of_fittedRooms M src hkept K R' R_base
      hK_ref_K'' hPO hfit_K_K''
  have hfit_out : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R'' :=
    roomFits_output_complete M src hsrc K R_base R R' R''_base hR hfits hfits''_base hprep_ref
  have hjoins_out : R''.retainedJoins = R'.retainedJoins := by
    change R''_base.retainedJoins = R'.retainedJoins
    rw [hjoins_base]
    change (joinWithRoomFull R_base prepK'' R' O).retainedJoins = R'.retainedJoins
    rw [joinWithRoomFull_retainedJoins]
    have hC := prep_controlsSame K''
    rw [hC.retainedJoins]
    rfl
  have hcollar_out : R'.collarWindowConstant ≤ R''.collarWindowConstant := by
    change R'.collarWindowConstant ≤ R''_base.collarWindowConstant
    have h1 : R'.collarWindowConstant = prepK''.collarWindowConstant :=
      (prep_controlsSame K'').collarWindowConstant.symm
    have h2 : prepK''.collarWindowConstant = (joinWithRoomFull R_base prepK'' R' O).collarWindowConstant := rfl
    rw [h1, h2]
    exact hcollar_base
  have hback_out : R''.backstep ≤ R.backstep + minShift := by
    change R''_base.backstep ≤ R.backstep + minShift
    have hR_back : R.backstep = R_base.backstep := by rw [hR]; rfl
    rw [hR_back]
    exact hback_base
  refine ⟨R'', href_out, hext_out, hfit_out, hjoins_out, hcollar_out, minShift, hminShift, hback_out, ?_⟩
  intro shift hshift
  obtain ⟨S'_base, hexact_base, hfloor_base, hsucc_base, hexpr_base, hthresh_base, hphase_base, hcert_base', hgrowth_base, hdom_base⟩ :=
    hshift_base shift hshift
  have hPY'' : prepK''.Refines R''_base := hprep_ref.trans href_base
  have hjoins'' : R''_base.retainedJoins = K''.retainedJoins := by
    rw [hjoins_base]
    change (joinWithRoomFull R_base prepK'' R' O).retainedJoins = K''.retainedJoins
    rw [joinWithRoomFull_retainedJoins]
    exact (prep_controlsSame K'').retainedJoins
  let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons boundsOfBase M.coverage hPY'' hjoins'' S'_base
  have hexact' : S'.Exact :=
    overlay_exact_of_base_exact V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase M.coverage hPY'' hjoins'' S'_base hexact_base
  have hfloor' : S'.StartFloor :=
    overlay_startFloor V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase M.coverage hPY'' hjoins'' S'_base hfloor_base
  have hsucc' : S.Successor shift S' :=
    overlay_successor V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase M.coverage shift S_base R S himage hR hPY'' hjoins'' S'_base hsucc_base
  have hexpr' : ExpressionsKept S.family S'.family :=
    overlay_expressionsKept V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase M.coverage S_base R S himage hPY'' hjoins'' S'_base hexpr_base
  have hthresh' : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor :=
    overlay_sinceAnchor V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase M.coverage hPY'' hjoins'' S'_base hthresh_base
  have hphase' : UniformHorizontalPhase S'.family :=
    overlay_horizontalPhase V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase M.coverage hPY'' hjoins'' S'_base hphase_base
  have hcert' : (U.TransportCertificate OverlayHistory.baseHistory U.rateConstant
      (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) R'' S' := by
    refine ⟨⟨R''_base, S'_base,
      overlaySelectedHistoryFamily_imageAlong V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase M.coverage hPY'' hjoins'' S'_base,
      hcert_base'⟩, ?_⟩
    intro L hL
    exact overlayWorkingGrowth V U M src hPY'' S'_base.family S'_base.evaluation hL
      (U.certified_growth R''_base S'_base hcert_base')
  have hgrowth' : S'.GrowthAt R' (fun L => M.growthTransport L (U.growthBound (M.prepare L))) := by
    intro L hL
    let L_K := L.withRoom K.ordinary
    have hL_K : L_K.GrowthExtension K'' := growthExtension_withRoom L R' K.ordinary hL
    have hprepL_K : (M.prepare L_K).GrowthExtension prepK'' :=
      preparedGrowthExtension_of_src M src src_refines prep_controlsSame hL_K
    have hprepL_R'_base : (M.prepare L_K).GrowthExtension R'_base :=
      growthExtension_trans_joinWithRoomFull R_base prepK'' R' (M.prepare L_K) O hprepL_K hprep_ref
    have hbase := hgrowth_base (M.prepare L_K) hprepL_R'_base
    refine ⟨?_, ?_⟩
    · exact growthAt_overlay_step V U M src src_refines prep_controlsSame hPY'' S'_base.family
        S'_base.evaluation hL_K hbase.1
    · intro q
      exact growthAt_overlay_step V U M src src_refines prep_controlsSame ((S'_base.request q).symm ▸ hPY'')
        (V.state (S'_base.history q)).family (V.state (S'_base.history q)).evaluation hL_K (hbase.2 q)
  have hdom' : ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
      ((S.family.test i).geometry.room sign j).domain := by
    intro i sign j z hz
    have hz_base : z ∈ ((S'_base.family.test i).geometry.room sign j).domain :=
      (S'_base.family.test i).weaken_domain_subset
        (PacketRequest.overlay_refines_right ((M.refines _).trans hPY'')) hz
    have hz_in : z ∈ ((S_base.family.test i).geometry.room sign j).domain := hdom_base i sign j hz_base
    exact test_overlay_room_domain V U P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons boundsOfBase
      i sign j z R S R_base S_base himage hz_in
  exact ⟨S', hexact', hfloor', hsucc', hexpr', hthresh', hphase', hcert', hgrowth', hdom'⟩

/- Follow the fitted-room overlay rebase construction, replacing the base rebase call
   by hdomains. Retain every request, fit, join, collar, growth and certification output.
   Overlay the SAME returned base successor after the common request and shift choice.
   Transfer its same-index domain inclusion through selected-history test identities;
   choose no independent successor and make no stronger fitted-room assumption.
   Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/-- Coordinate rebases retain the source family's angular-domain inclusion.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem coordinateTransportProduction_rebaseDomains
    (P : RealPacketField Tag F n b) (j : Fin n)
    (hdomains : CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors) :
    CertifiedFamilyRebaseDomains (coordinateTransportProduction P j) := by
  exact ofPreparedEvaluationMap_rebaseDomains_of_transport_of_fittedRooms
    P.data.availability P.data.uniform_forward_anchors (coordinateRegime P j)
    (coordinateRestriction P j) (coordinateMap P j) (fun R => (coordinatePreplan P j R).working)
    (fun R => (coordinatePreplan P j R).refines) (coordinate_prep_controlsSame P j) (fun _ _ ht _ => ht)
    (coordinate_itemReceipt P j)
    (coordinatePlan_working P j) (coordinatePlan_comparisons P j)
    (fun ι _ O hPO A_base E_base B => coordinateBoundsOfBase P j ι (O := O) hPO A_base E_base B)
    (coordinatePrep_roomFit P j) (coordinatePrep_keepsFittedRooms P j) (fun _ _ => ⟨_, rfl⟩) (coordinateSrc_roomFit P j)
    hdomains


end Hilbert16.OrdinaryPacketPackages

