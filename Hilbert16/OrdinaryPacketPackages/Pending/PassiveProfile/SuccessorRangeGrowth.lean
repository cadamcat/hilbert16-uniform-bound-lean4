import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.HistoryWordGuard
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ExactRestrictedSelectedFamily
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.FamilyLiftOfRange
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.InitialFamilyLift
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.LaterComplexRange
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.LaterRoomControlsAcrossDimensions
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.NormalizedJoinGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RestoredWorkingRequestFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RestoredWorkingRoomFits
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredRangeReification
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredSuccessorFloor
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.SuccessorRangeGrowth.Support
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.WorkingSourceSuccessorRequest
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Certified retained profile families continue at later finite requests
with one common anchor shift, preserving the actual scalar paths and their
source-linked real margin at the same request growth constants.
Source: 03-separation.tex:91–112,1211–1287,1335–1374;
04-calculus.tex:40–77,93–127,288–304,746–784,1089–1144. -/
/- Retain the certificate's SAME source tuple, stored members and fixed K.
Normalize the source join's room, apply the source certified successor clause,
and restore the original outer room in the reached passive request.
Reify scalars at the reached source order before choosing the shift threshold;
combine the later strip/range bounds, lift and choose exact selected histories.
Transport growth and actual retained paths/joins, expressions and phase; keep
that SAME source successor and outer room in the new range certificate. -/
theorem passiveStoredProfile_successorRangeGrowthClause
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀) :
    CertifiedSuccessorGrowthClause V U₀.rateConstant
      (fun X => U₀.growthBound (passivePushRequest r X))
      (fun R S => PassiveStoredRangeCertified P q r V₀ V e U₀ R S) := by
  intro R S hCert R' hLater held hRoom hFit _
  obtain ⟨R₀, W, S₀, stored, K, hR, hPushRefines, hImage, hCert₀,
      hMembers, hOld, hK, hTargetBound, _, hMargin, hReify⟩ :=
    passiveStoredRangeCertified_reification_exists P q r V₀ V e state U₀ R S hCert
  subst hR
  let J := (passiveJoinRequest r W R' 1 zero_lt_one).withRoom W.ordinary
  have hHeldJ : HeldDemandsKept W J :=
    passiveJoinRequest_heldInRooms r zero_lt_one hPushRefines
      (passiveWorkingRequest r R₀ W).ordinary W.ordinary held
  obtain ⟨hLaterJ, hRoomJ, hFitJ⟩ :=
    passiveWorkingRequest_sourceSuccessorRequest_facts P r R₀ W hPushRefines R' hLater hFit
      1 zero_lt_one
  obtain ⟨W', hRefJ, hLaterW, hFitW, hJoinsW, hCollarW,
      sourceMin, hSourceMin0, hBackstepW, hSourceSucc⟩ :=
    U₀.forward_families.successors W S₀ hCert₀ J hLaterJ hHeldJ hRoomJ hFitJ
      (U₀.certified_background_later W S₀ hCert₀ J hLaterJ hHeldJ hFitJ)
  let outer := R'.withRoom R₀.ordinary
  let reached := passiveWorkingRequest r outer W'
  obtain ⟨hOuterPushRefines, hRefReached, hLaterReached,
      hJoinsReached, hBackstepReached, hCollarReached⟩ :=
    passiveRestoredWorkingRequest_facts r R₀ W hPushRefines R' hLater hRoom
      1 zero_lt_one W' hLaterW hRefJ
  have hFitReached :
      OrdinaryRoomFits (passiveCore P q r) (passiveWorkingRequest r R₀ W) reached :=
    passiveRestoredWorkingRequest_roomFits P r R₀ W R' W' hFit hFitW
  obtain ⟨scalar, hScalarFields, hScalarFull, hScalarInit, hSValue, _, _, hSProj⟩ :=
    hReify W'.jetOrder
  obtain ⟨roomMin, D, _, _, hLaterRoom⟩ :=
    passiveProfile_laterRoomControls_across_dimensions_exists (n' := n) (b' := b)
      S.family S.controls S.anchors_far scalar hScalarFull hScalarInit.1 (W'.backstep + 2)
  obtain ⟨rangeMin, _, hLaterRange⟩ :=
    passiveProfile_laterComplexRange_exists r R₀.ordinary S.family
      (fun a => (stored a).target) K hK hTargetBound scalar hScalarFull hSValue hMargin
      (W'.backstep + 2)
  let minShift : ℝ := max (max sourceMin W'.backstep) (max roomMin rangeMin)
  have hMinShift0 : 0 ≤ minShift :=
    hSourceMin0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBackstepOut :
      reached.backstep ≤ (passiveWorkingRequest r R₀ W).backstep + minShift := by
    have hSrcLe : sourceMin ≤ minShift := (le_max_left _ _).trans (le_max_left _ _)
    have hWorkBs : (passiveWorkingRequest r R₀ W).backstep = W.backstep := rfl
    linarith [hBackstepReached, hBackstepW, hSrcLe, hWorkBs]
  have hJoinsOut : reached.retainedJoins = R'.retainedJoins :=
    hJoinsReached.trans hJoinsW
  have hCollarOut : R'.collarWindowConstant ≤ reached.collarWindowConstant := by
    have hJCol : J.collarWindowConstant = R'.collarWindowConstant := rfl
    linarith [hCollarW, hCollarReached, hJCol]
  refine ⟨reached, hRefReached, hLaterReached, hFitReached, hJoinsOut, hCollarOut,
    minShift, hMinShift0, hBackstepOut, ?_⟩
  intro shift hShift
  have hShiftSource : sourceMin ≤ shift :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hShift
  have hShiftBs : W'.backstep ≤ shift :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hShift
  have hShiftRoom : roomMin ≤ shift :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hShift
  have hShiftRange : rangeMin ≤ shift :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hShift
  obtain ⟨B, hBExact, _, hBSucc, hBExpr, hBClock, hBPhase, hBCert, hBGrowthJ⟩ :=
    hSourceSucc shift hShiftSource
  have hBGrowthOuter : B.GrowthAt (passivePushRequest r outer) U₀.growthBound :=
    passiveNormalizedJoin_sourceGrowthAt P q r V₀ U₀ R₀ W R' hLater 1 zero_lt_one W' B hBGrowthJ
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
      (passiveWorkingRequest r R₀ W) S W W' S₀ B hCert.1.1 hImage shift hBSucc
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
    have hbs : reached.backstep = W'.backstep := rfl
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
  have hRangeCert : PassiveStoredRangeCertified P q r V₀ V e U₀ reached S' := by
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
    SuccessorRangeGrowthProof.growthAt_of_withRoom P r V₀ V U₀ R₀ R' reached S' hS'GrowthOuter
  exact ⟨S', hS'Exact, hStartFloor, hSucc, hExpr, hClock, hPhase, hRangeCert, hGrowthAt⟩

end Hilbert16.OrdinaryPacketPackages
