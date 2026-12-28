import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.HistoryWordGuard
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RebaseDomainsClause
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomGrowthAt
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomRangeCopy
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomRangeTransport
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomRebaseRequestFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomRebaseRoomFits
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomSuccessorData
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.CommonCutGuard
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ExactRestrictedSelectedFamily
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.FamilyLiftOfRange
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.InitialFamilyLift
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.LaterComplexRange
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.LaterRoomControlsAcrossDimensions
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.OrdinaryRoomIntersection
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ProjectedJoinGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ProjectedSourceRequest
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RetainedSourceRange
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.SourceCutProjectedRange
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.SourceCutSuccessor
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredRangeReification
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredRoomDomains
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredSuccessorFloor
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.SuccessorRangeGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.SuccessorRangeGrowth.Support
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A retained profile family continues in a supplied smaller actual room,
with the same ordinary functions and original source-linked scalar data.
Source: 03-separation.tex:91–112,1211–1287,1335–1374;
04-calculus.tex:40–77,93–127,288–304,746–784,1089–1144. -/
/- Keep the current family and its actual source certificate. Fix one admissible
common cut shift d and one certified source cut B before the later request.
Use current full ordinary range to supply the projected range on B, then
sourceDomains to obtain one reached request and threshold sigma for that B.
At every total shift t beyond d + sigma use its source successor at t - d;
retain the same-index domain inclusion to recover full profile range, and
use the total-shift successor transport with the exact lifted histories.
Intersect the later actual room with the restored working room before
copying the result; keep the real margin measured in the original outer room. -/
theorem passiveActualRoom_rebaseRangeGrowthWithDomains_of_sourceCuts
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (sourceCuts : Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions U₀)
    (sourceDomains : Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains U₀) :
    CertifiedRebaseDomainsClause (passiveActualRoomAvailability V) U₀.rateConstant
      (fun L => U₀.growthBound (passivePushRequest r L))
      (fun R S => PassiveActualRoomRangeCertified P q r V₀ V e U₀ R S) := by
  intro R Sactual hCert R' hLaterActual held hRangeActual hFitActual _
  rcases hCert with ⟨Rbase, S, O, values, hR, hOSmall, hOLarge,
    hFam, hEval, hImageActual, hCertS⟩
  subst R
  obtain ⟨R₀, W, S₀, stored, K, hRbase, hPushRefines, hImage, hCert₀,
      hMembers, hOld, hK, hTargetBound, _, hMargin, hReify⟩ :=
    passiveStoredRangeCertified_reification_exists P q r V₀ V e state U₀ Rbase S hCertS
  subst Rbase
  have hFamEq := eq_of_heq hFam
  have hRange : ∀ a sign j z,
      z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ R'.ordinary.larger := by
    rw [hFamEq] at hRangeActual
    exact hRangeActual
  have hLater : LaterRequestExtension (passiveWorkingRequest r R₀ W) R' := by
    rcases hLaterActual with ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor,
      hb, hs, hg, hreq⟩, hmax, hang, hsafe, hcol, hnorm⟩
    exact ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb,
      hs.trans hOSmall, hg.trans hOLarge, hreq⟩, hmax, hang, hsafe, hcol, hnorm⟩
  have hFit : OrdinaryRoomFits (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary) R' := hFitActual
  obtain ⟨d, hd0, hGuard⟩ :=
    passiveStoredCertified_commonCut_guard P q r V₀ V e state U₀
      (passiveWorkingRequest r R₀ W) S W S₀ hCertS.1.1 hImage W.backstep
  let anchor₀ : ℕ → ℝ := fun a => (S₀.family.test a).workingAnchor + d
  let cut₀ : ℕ → ℝ := fun a => anchor₀ a - W.backstep
  have above (a : ℕ) :
      max (S₀.family.test a).geometry.commonStart (S.family.test a).geometry.commonStart ≤ cut₀ a :=
    (hGuard d le_rfl a).2.trans (sub_le_self _ zero_le_two)
  obtain ⟨cutSource, hCutCert, hCut, hCutLift, hCutThresh⟩ :=
    sourceCuts W S₀ cut₀ anchor₀ hCert₀ (fun a => (le_max_left _ _).trans (above a))
      (fun a => (hGuard d le_rfl a).1) (fun _ => rfl)
  let projected := passiveProjectedRoom r R'.ordinary
  let J := (passiveJoinRequest r W R' 1 zero_lt_one).withRoom projected
  obtain ⟨hLaterJ, hFitJ⟩ :=
    passiveProjectedSourceRequest_facts P r R₀ W hPushRefines R' hLater hFit 1 zero_lt_one
  have hHeldJ : HeldDemandsKept W J :=
    passiveJoinRequest_heldInRooms r zero_lt_one hPushRefines O projected held
  have hSourceCutGe : ∀ a, (S.family.test a).geometry.commonStart ≤ cut₀ a :=
    fun a => (le_max_right _ _).trans (above a)
  have hRangeCut : ∀ a sign j z,
      z ∈ ((cutSource.family.test a).geometry.room sign j).domain →
      (cutSource.family.test a).ordinary.value z ∈ J.ordinary.larger :=
    passiveStoredProfileFamily_sourceCut_projectedRange P q r V₀ V e state U₀.rateConstant
      (passiveWorkingRequest r R₀ W) S W S₀ stored hMembers hOld cut₀ anchor₀
      cutSource.family hCut hSourceCutGe R'.ordinary hRange
  obtain ⟨W', hRefJ, hLaterW, hFitW, hJoinsW, hCollarW,
      sourceMin, hSourceMin0, hBackstepW, hSourceSucc⟩ :=
    sourceDomains W cutSource hCutCert J hLaterJ hHeldJ hRangeCut hFitJ
      (U₀.certified_background_later W cutSource hCutCert J hLaterJ hHeldJ hFitJ)
  let outer := R'.withRoom R₀.ordinary
  let inner := passiveWorkingRequest r outer W'
  obtain ⟨O', hO'Small, hO'Large, hO'Slack⟩ :=
    passiveOrdinaryRoom_intersection_exists R'.ordinary inner.ordinary
  have hO'RSmall : O'.smaller ⊆ R'.ordinary.smaller := by
    rw [hO'Small]; exact Set.inter_subset_left
  have hO'RLarge : O'.larger ⊆ R'.ordinary.larger := by
    rw [hO'Large]; exact Set.inter_subset_left
  have hO'InnerSmall : O'.smaller ⊆ inner.ordinary.smaller := by
    rw [hO'Small]; exact Set.inter_subset_right
  have hO'InnerLarge : O'.larger ⊆ inner.ordinary.larger := by
    rw [hO'Large]; exact Set.inter_subset_right
  let reached := inner.withRoom O'
  obtain ⟨hOuterPushRefines, hRefReached, hLaterReached,
      hJoinsReached, hBackstepReached, hCollarReached⟩ :=
    passiveActualRoom_rebaseRequest_facts r R₀ W hPushRefines O R' hLaterActual
      1 zero_lt_one W' hLaterW hRefJ O' hO'RSmall hO'RLarge
  have hFitReached : OrdinaryRoomFits (passiveCore P q r)
      (((passiveWorkingRequest r R₀ W).withRoom O).withRoom R'.ordinary) reached :=
    passiveActualRoom_rebaseRoomFits P r R₀ W R' W' O' hFit hFitW
  obtain ⟨scalar, hScalarFields, hScalarFull, hScalarInit, hSValue, _, _, hSProj⟩ :=
    hReify W'.jetOrder
  obtain ⟨roomMin, D, _, _, hLaterRoom⟩ :=
    passiveProfile_laterRoomControls_across_dimensions_exists (n' := n) (b' := b)
      S.family S.controls S.anchors_far scalar hScalarFull hScalarInit.1 (W'.backstep + 2)
  obtain ⟨rangeMin, _, hLaterRange⟩ :=
    passiveProfile_laterComplexRange_exists r R₀.ordinary S.family
      (fun a => (stored a).target) K hK hTargetBound scalar hScalarFull hSValue hMargin
      (W'.backstep + 2)
  let minShift : ℝ := max (max (d + sourceMin) W'.backstep) (max roomMin rangeMin)
  have hMinShiftSource : d + sourceMin ≤ minShift :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hMinShift0 : 0 ≤ minShift := by linarith
  have hBackstepOut : reached.backstep ≤
      ((passiveWorkingRequest r R₀ W).withRoom O).backstep + minShift := by
    have hWorkBs : ((passiveWorkingRequest r R₀ W).withRoom O).backstep = W.backstep := rfl
    linarith [hBackstepReached, hBackstepW, hWorkBs]
  have hJoinsOut : reached.retainedJoins = R'.retainedJoins :=
    hJoinsReached.trans hJoinsW
  have hCollarOut : R'.collarWindowConstant ≤ reached.collarWindowConstant := by
    have hJCol : J.collarWindowConstant = R'.collarWindowConstant := rfl
    linarith [hCollarW, hCollarReached, hJCol]
  refine ⟨reached, hRefReached, hLaterReached, hFitReached, hJoinsOut, hCollarOut,
    minShift, hMinShift0, hBackstepOut, ?_⟩
  intro shift hShift
  have hShiftSource : sourceMin ≤ shift - d := by linarith
  have hShiftBs : W'.backstep ≤ shift :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hShift
  have hShiftRoom : roomMin ≤ shift :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hShift
  have hShiftRange : rangeMin ≤ shift :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hShift
  obtain ⟨B, hBExact, _, hBSuccCut, hBExprCut, hBClock, hBPhase, hBCert, hBGrowthJ, hBDom⟩ :=
    hSourceSucc (shift - d) hShiftSource
  obtain ⟨hBSucc, hBExpr⟩ :=
    passiveSourceCut_successor S₀ cutSource B cut₀ d shift hCut hCutLift hCutThresh
      hBSuccCut hBDom hBExprCut
  have hBGrowthOuter : B.GrowthAt (passivePushRequest r outer) U₀.growthBound :=
    passiveProjectedJoin_sourceGrowthAt P q r V₀ U₀ R₀ W R' 1 zero_lt_one projected W' B hBGrowthJ
  let cut : ℕ → ℝ := fun a =>
    max (B.family.test a).geometry.commonStart ((B.family.test a).workingAnchor - W'.backstep - 2)
  have hCutGe : ∀ a, (B.family.test a).geometry.commonStart ≤ cut a := fun _ => le_max_left _ _
  have hCutBefore : ∀ a, cut a = (B.family.test a).workingAnchor - W'.backstep := by
    intro a
    unfold cut
    rw [(B.family.test a).geometry_backstep]
    exact max_eq_left (sub_le_self _ zero_le_two)
  obtain ⟨Q, hQAnchor, hQFloor, ⟨angularQ⟩⟩ :=
    passiveStored_sourceSuccessor_floorRestriction_exists P q r V₀ restriction V e state U₀
      (passiveWorkingRequest r R₀ W) S W W' S₀ B hCertS.1.1 hImage shift hBSucc
  obtain ⟨hQStrip, hQDeriv, hQTaylor⟩ := hLaterRoom shift hShiftRoom W' Q.controlled.family hQFloor
  have hQRoomInit : ScalarInitialRoomControls scalar
      (fun a sign j => ((Q.controlled.family.test a).geometry.room sign j).domain)
      (fun a => (Q.controlled.family.test a).geometry.commonStart) :=
    ⟨hQStrip, D, fun a sign j z hz => (hQDeriv a sign j z hz).2⟩
  have hTube : W'.ordinary.larger ⊆ passivePushLarger r R₀.ordinary :=
    SuccessorRangeGrowthProof.sourceTube_subset r R₀ W W' hPushRefines hLaterW
  have hQProj : ∀ a z,
      passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0)) =
          (Q.controlled.family.test a).ordinary.value z := by
    intro a z
    rw [hSProj a z, congrFun (hBSucc a).1.2.2.2.2.2 z,
      ← congrFun (congrArg OrdinaryTest.value (Q.controlled.tests a).ordinary) z]
  obtain ⟨hQRange, hQMargin⟩ :=
    hLaterRange shift hShiftRange W' Q.controlled.family hTube hQFloor hQStrip hQProj
  have hScalarStart : ∀ a,
      (scalar a).start ≤ (Q.controlled.family.test a).workingAnchor - W'.backstep := by
    intro a
    have hStartEq : (scalar a).start = (S.family.test a).geometry.commonStart :=
      (hScalarFields a).2.2.2.1
    linarith [hStartEq, (S.family.test a).commonStart_lt_workingAnchor, hQAnchor a, hShiftBs]
  have hActive (a : ℕ) : (S.family.test a).geometry.commonStart ≤
      (Q.controlled.family.test a).workingAnchor - W'.backstep :=
    (hScalarFields a).2.2.2.1.ge.trans (hScalarStart a)
  obtain ⟨L, hLAnchor, hLDomain, _, _, hLValue, hLRef⟩ :=
    passiveProfileFamilyLift_of_range r outer W' hOuterPushRefines Q.controlled.family
      (fun a => (stored a).target) K hK hTargetBound scalar (hScalarFull.mono hActive) hQStrip hScalarStart
      hQProj hQRange ⟨D, fun a sign j z hz => (hQDeriv a sign j z hz).2⟩
      (ordinaryDerivativeTaylor_of_profile (hQTaylor W'.taylorOrder) _ (fun a => (stored a).target)
        K hK hTargetBound (fun _ _ => rfl) (fun _ _ _ => rfl))
  have hLAnchorB : ∀ a, (L.lift a).anchor = (B.family.test a).workingAnchor := by
    intro a
    exact (hLAnchor a).trans (Q.controlled.tests a).anchor
  have hLDomainB : ∀ a,
      (L.lift a).ordinary.domain = (scalar a).domain ∩ (B.family.test a).ordinary.domain := by
    intro a
    rw [hLDomain a, (Q.controlled.tests a).ordinary]
  obtain ⟨S', stored', hS'Fam, hS'Eval, hS'Hist, _, hS'Image,
      hS'Controlled, hS'GrowthOuter, hS'Exact⟩ :=
    passiveExactRestrictedProfileSelectedFamily_exists P q r V₀ restriction V e state U₀
      outer W' hOuterPushRefines B hBExact hBCert hBGrowthOuter cut hCutGe hCutBefore Q
      angularQ L (fun a => (stored a).target) scalar
      (hScalarFull.mono (fun a => by
        have h := hActive a
        rw [(Q.controlled.tests a).anchor] at h
        exact h)) hLAnchorB hLValue hLRef
      hLDomainB hQRoomInit K hK hTargetBound
  have hThreshEq : S'.family.threshold = B.family.threshold := by
    rw [hS'Fam]
    exact Q.controlled.threshold
  have hStartFloor : S'.StartFloor := by
    refine Filter.Eventually.of_forall (fun a => ?_)
    have hwa : (S'.family.test a).workingAnchor = (S.family.test a).workingAnchor + shift := by
      rw [hS'Fam]
      exact (hLAnchor a).trans (hQAnchor a)
    have hcs : (S'.family.test a).geometry.commonStart =
        (Q.controlled.family.test a).geometry.commonStart := by
      rw [hS'Fam]; rfl
    have hbs : (passiveWorkingRequest r outer W').backstep = W'.backstep := rfl
    linarith [hQFloor a, hwa, hcs, hbs]
  have hSucc : S.Successor shift S' :=
    SuccessorRangeGrowthProof.successor_of_exactLift P r V₀ V e state U₀.rateConstant
      R₀ W W' S S₀ stored hMembers hOld shift B hBSucc cut hCutGe Q hQAnchor outer L
      hLAnchor scalar hSValue hLValue S' hS'Fam hS'Eval
  have hExpr : ExpressionsKept S.family S'.family := by
    intro expr hexpr
    obtain ⟨t₀, ht₀, heq₀⟩ := hImage.2.2 expr hexpr
    obtain ⟨t₁, ht₁, heq₁⟩ := hBExpr t₀ ht₀
    exact ⟨t₁, hThreshEq ▸ ht₁, heq₀.trans heq₁⟩
  have hClock : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor := by
    obtain ⟨t, ht, hteq⟩ := hBClock
    exact ⟨t, hThreshEq ▸ ht, hteq⟩
  have hPhase : UniformHorizontalPhase S'.family :=
    SuccessorRangeGrowthProof.uniformHorizontalPhase_of_lift P r V U₀.rateConstant
      hBPhase Q.controlled L S' hS'Fam
  have hRangeCert : PassiveStoredRangeCertified P q r V₀ V e U₀ inner S' := by
    refine ⟨hS'Controlled, fun a => ⟨stored' a, by rw [hS'Hist a, Equiv.symm_apply_apply]⟩,
      outer, W', B, rfl, hOuterPushRefines, hS'Image, hBCert, ?_⟩
    intro a u hu
    have huQ : (Q.controlled.family.test a).geometry.commonStart < u := by
      rw [hS'Fam] at hu
      exact hu
    have hVal : (S'.family.test a).ordinary.value (u : ℂ) =
        profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value (u : ℂ) 0) := by
      rw [hS'Fam]
      exact hLValue a (u : ℂ)
    rw [hVal]
    exact hQMargin a u huQ
  have hGrowthAt : S'.GrowthAt R' (fun X => U₀.growthBound (passivePushRequest r X)) :=
    SuccessorRangeGrowthProof.growthAt_of_withRoom P r V₀ V U₀ R₀ R' inner S' hS'GrowthOuter
  have hRetainedRange :=
    passiveStoredProfileFamily_retainedSourceRange P q r V₀ V e state U₀.rateConstant
      (passiveWorkingRequest r R₀ W) S W S₀ stored hMembers hOld cut₀ anchor₀
      cutSource.family hCut hSourceCutGe W' B.family hBDom scalar
      (fun a => (hScalarFields a).2.1) R'.ordinary hRange
  have values' : ∀ a sign j z,
      z ∈ ((S'.family.test a).geometry.room sign j).domain →
      (S'.family.test a).ordinary.value z ∈ O'.larger := by
    intro a sign j z hz
    rw [hO'Large]
    constructor
    · have hzQ : z ∈ ((Q.controlled.family.test a).geometry.room sign j).domain := by
        rw [hS'Fam] at hz; exact hz
      have hzB := hzQ
      rw [(Q.controlled.tests a).domains sign j] at hzB
      rw [hS'Fam]
      change (L.lift a).ordinary.value z ∈ R'.ordinary.larger
      rw [hLValue a z]
      exact hRetainedRange a sign j z hzB.1
    · exact ((S'.family.test a).room_ordinary_range hz).2
  obtain ⟨Sactual', hActualCert, hActualFam, hActualEval, hActualImage, hActualExact⟩ :=
    passiveActualRoom_rangeCertifiedCopy P q r V₀ V e U₀ inner S' hRangeCert O'
      hO'InnerSmall hO'InnerLarge values'
  obtain ⟨hActualSucc, hActualExpr, hActualClock, hActualPhase, hActualFloor⟩ :=
    passiveActualRoom_successorData S S' O O' values values' Sactual Sactual' hFamEq
      hActualFam hEval hActualEval shift hSucc hExpr hClock hPhase hStartFloor
  have hActualGrowth :=
    passiveActualRoom_growthAt S' O' values' Sactual' hActualFam hActualEval
      hActualImage R' (fun X => U₀.growthBound (passivePushRequest r X)) hGrowthAt
  have hStoredDomains := passiveStoredProfileFamily_roomDomains P q r V₀ V e state
    U₀.rateConstant (passiveWorkingRequest r R₀ W) S W S₀ stored hMembers hOld
  have hDomains : ∀ i sign j, ((Sactual'.family.test i).geometry.room sign j).domain ⊆
      ((Sactual.family.test i).geometry.room sign j).domain := by
    intro i sign j z hz
    rw [hActualFam] at hz
    change z ∈ ((S'.family.test i).geometry.room sign j).domain at hz
    rw [hS'Fam] at hz
    change z ∈ ((Q.controlled.family.test i).geometry.room sign j).domain at hz
    rw [(Q.controlled.tests i).domains sign j] at hz
    have hzCut := hBDom i sign j hz.1
    rw [(hCut i).domains sign j] at hzCut
    rw [hFamEq]
    change z ∈ ((S.family.test i).geometry.room sign j).domain
    rw [hStoredDomains i sign j]
    have hzStart : (S.family.test i).geometry.commonStart < z.re := by
      have hcut : cut₀ i < z.re := hzCut.2
      exact (hSourceCutGe i).trans_lt hcut
    exact ⟨hzCut.1, hzStart⟩
  exact ⟨Sactual', hActualExact hS'Exact, hActualFloor, hActualSucc, hActualExpr,
    hActualClock, hActualPhase, hActualCert, hActualGrowth, hDomains⟩

/-- A retained profile family continues in a supplied smaller actual room,
with the same ordinary functions and original source-linked scalar data.
Source: 03-separation.tex:91–112,1211–1287,1335–1374;
04-calculus.tex:40–77,93–127,288–304,746–784,1089–1144. -/
theorem passiveActualRoom_rebaseRangeGrowthClause_of_sourceCuts
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (sourceCuts : Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions U₀)
    (sourceDomains : Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains U₀) :
    CertifiedRebaseClause (passiveActualRoomAvailability V) U₀.rateConstant
      (fun L => U₀.growthBound (passivePushRequest r L))
      (fun R S => PassiveActualRoomRangeCertified P q r V₀ V e U₀ R S) :=
  (passiveActualRoom_rebaseRangeGrowthWithDomains_of_sourceCuts P q r V₀ restriction
    V e state U₀ sourceCuts sourceDomains).forget

end Hilbert16.OrdinaryPacketPackages
