import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedNextItems
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRoomFit
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.FactorDemandNext
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.NextRequestRoomFit
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceBoxesExtension
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceBoxesMerge
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceLabelsMergeSubset
import Hilbert16.ExponentialMonomial.SourceControls.PacketData
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # Angular domain inclusion for certified exponential monomial rebases -/

set_option autoImplicit false
noncomputable section

open private monomialSourceFamily displayedSource_merge_growthExtension
  forwardMerge_roomFit monomialSelectedOfBase monomialSelectedOfBase_exact
  monomialSelectedOfBase_certified monomialSelectedOfBase_growthAt
  from Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies

namespace Hilbert16.EliminationCenterPackages

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.PacketCalculus Hilbert16.Retest
  Hilbert16.OneRateLayers.PathSupply

/-- The displayed monomial rebase retains every certified rebase output
and inclusion in the original family's angular rooms.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–354.

Recover the certified base family as in monomialRebase. Use source at the
same prepared next request in place of the weaker base rebase clause.
Lift its returned family with its supplied growth and certificate. The
displayed history tests keep the base geometry, carrying domain inclusion
through the original history image to the displayed output rooms. -/
theorem displayedSourceData_certifiedFamilyRebaseDomains
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (source : CertifiedFamilyRebaseDomains D.uniform_forward_anchors) :
    CertifiedFamilyRebaseDomains
      (displayedSourcePacketData C D γ scaleCoeff scaleRep).uniform_forward_anchors := by
  intro R S hS R' hLater held hval hfit _
  obtain ⟨⟨Q, S0, hImage, hcert⟩, _⟩ := hS
  obtain ⟨href, hTaylor, htests, hlifts⟩ :=
    monomialSourceFamily C D γ scaleCoeff scaleRep S S0 hImage
  have hbase0 : (D.availability.state (S.history 0).baseHistory).request = Q := by
    rw [hImage.1 0, S0.request 0]
  have hR : R = displayedMergeRequest F C γ scaleCoeff scaleRep (S.history 0).request Q := by
    have h := S.request 0
    change displayedMergeRequest F C γ scaleCoeff scaleRep (S.history 0).request
      (D.availability.state (S.history 0).baseHistory).request = R at h
    rw [hbase0] at h
    exact h.symm
  have hsrc0 : (displayedSourceRequest F C γ scaleCoeff scaleRep (S.history 0).request).Refines Q := by
    rw [← hbase0]
    exact (S.history 0).source_refines
  have hsit : (displayedSourceRequest F C γ scaleCoeff scaleRep R).GrowthExtension Q := by
    rw [hR]
    exact displayedSource_merge_growthExtension F C γ scaleCoeff scaleRep _ Q hsrc0
  have hclosedLabels : displayedOutputLabels F C γ scaleCoeff R ⊆ R.labels := by
    rw [hR, displayedOutputLabels_merge]
    exact Finset.Subset.rfl
  have hclosedUses : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R, u ∈ R.domainUses := by
    simpa only [hR, displayedMergeRequest, displayedSourceRequest] using displayedSourceUses_merge_subset F C γ scaleCoeff scaleRep
      (S.history 0).request Q
  have hroom :
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.smaller = R.ordinary.smaller ∧
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger = R.ordinary.larger := by
    simpa only [hR, displayedMergeRequest] using displayedSourceBoxes_merge F C γ scaleCoeff scaleRep
      (S.history 0).request Q hsrc0
  have hnewroom := displayedSourceBoxes_of_extension F C γ scaleCoeff scaleRep
    R R' hroom hLater.1 hfit
  let RN := displayedNextRequest C D γ scaleCoeff scaleRep Q R'
  have hLaterN : LaterRequestExtension Q RN := by
    have hSit : (S.history 0).workingRequest = R := S.request 0
    have h := displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep
      (S.history 0) R' (hSit.symm ▸ hLater)
    rw [hbase0] at h
    exact h
  have hheldN : HeldDemandsKept Q RN := by
    have hSit : (S.history 0).workingRequest = R := S.request 0
    have h := displayedNextRequest_held (S.history 0) (hSit.symm ▸ held)
    rw [hbase0] at h
    exact h
  have hsrcQroom : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines
      (Q.withRoom R'.ordinary) := by
    rcases hsit.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, _, _, hr⟩
    rcases hLater.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmall, hlarge, _⟩
    refine ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, ?_, ?_, hr⟩
    · rw [hroom.1]
      exact hsmall
    · rw [hroom.2]
      exact hlarge
  have hover : R.overlay (Q.withRoom R'.ordinary) = R.withRoom R'.ordinary := by
    rw [hR]
    rfl
  have hbaseFit := (displayedPrepare_roomFit F C γ scaleCoeff scaleRep).prepare_roomFits
    R R' (Q.withRoom R'.ordinary) hLater.1 (hover.symm ▸ hfit) hsrcQroom
  have hnextFit : OrdinaryRoomFits C (Q.withRoom RN.ordinary) RN := by
    change OrdinaryRoomFits C
      (Q.withRoom (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary) RN
    have h := displayedNextRequest_roomFit C D γ scaleCoeff scaleRep Q R' R'.ordinary hbaseFit
    simpa only [OrdinaryRoomFits, PacketRequest.withRoom, PacketRequest.NewLabel,
      PacketRequest.NewItemDomain, hnewroom.2] using h
  have hback : R.backstep = Q.backstep := by rw [hR]; rfl
  have oldRooms (q : ℕ) (sign : Bool) (j : Fin m) :
      ((S0.family.weaken href hTaylor).test q).geometry.room sign j =
        (S0.family.test q).geometry.room sign j :=
    (S0.family.test q).weaken_room_of_backstep href hback sign j
  have hbaseVal : ∀ q sign (j : Fin m) z,
      z ∈ ((S0.family.test q).geometry.room sign j).domain →
      (S0.family.test q).ordinary.value z ∈ RN.ordinary.larger := by
    intro q sign j z hz
    change _ ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.larger
    rw [hnewroom.2]
    have h := hval q sign j z (by rw [htests q, oldRooms]; exact hz)
    rw [htests q] at h
    exact h
  obtain ⟨Q', hRNQ', hQLater, hQfit, hQjoins, hQcollar, minShift, hmin0, hminB, hshifts⟩ :=
    source Q S0 hcert RN hLaterN hheldN hbaseVal hnextFit
      (D.uniform_forward_anchors.certified_background_later Q S0 hcert RN hLaterN hheldN hnextFit)
  have hsrcNext := displayedSource_growthExtension_next C D γ scaleCoeff scaleRep Q R'
  have hsrc := hsrcNext.refines.trans hRNQ'
  have hjoins : Q'.retainedJoins = R'.retainedJoins := hQjoins
  have hside : displayedSideNeed F C γ scaleCoeff R'
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R')) ≤
      Q'.minimumSideWeight := (le_max_right _ _).trans hRNQ'.2.2.2.2.1
  have hOutputLater : LaterRequestExtension R
      (displayedMergeRequest F C γ scaleCoeff scaleRep R' Q') := by
    have hs := displayedSourceRequest_refines F C γ scaleCoeff scaleRep R'
    have listed : R'.labels ⊆ displayedOutputLabels F C γ scaleCoeff R' :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hl := hLater.1.1.trans listed
    have hd := hLater.1.2.2.1
    have hu : ∀ u ∈ R.domainUses,
        u ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R').domainUses :=
      fun u h => hs.2.2.2.1 u (hLater.1.2.2.2.1 u h)
    have ht := hLater.1.2.2.2.2.2.2.1
    have kept := hLater.2.2.2.2.2.2
    rw [hR] at hl hd hu ht kept ⊢
    rcases hQLater with ⟨⟨_, hj, _, _, hw, he, _, hn, hjet, hTaylor, hb, hsmall, hlarge, hr⟩,
      heps, hbuffer, hsafe, hcollar, hnorm, _⟩
    exact ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hsmall, hlarge, hr⟩,
      heps, hbuffer, hsafe, hcollar, hnorm, kept⟩
  have hOutputFit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom R'.ordinary) (displayedMergeRequest F C γ scaleCoeff scaleRep R' Q') := by
    apply forwardMerge_roomFit F C γ scaleCoeff scaleRep R R' Q' R'.ordinary
      hclosedLabels hclosedUses hfit
    intro U hU hUn
    have h := hQfit.2.1 U hU (by simpa only [hR, displayedMergeRequest, PacketRequest.withRoom] using hUn)
    change closure (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.larger ⊆ U at h
    simpa only [hnewroom.2] using h
  refine ⟨_, displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R' Q' hsrc,
    hOutputLater, hOutputFit, hjoins, hQcollar, minShift, hmin0, ?_, fun shift hshift => ?_⟩
  · simpa only [hR, displayedMergeRequest] using hminB
  · obtain ⟨S0', hExact, hFloor, hSuccessor, hExpressions, hClock, hPhase, hCert, hGrowth, hDomains⟩ :=
      hshifts shift hshift
    let S' := monomialSelectedOfBase C D γ scaleCoeff scaleRep S0' RN hGrowth hsrcNext
      hsrc hjoins hside
    have hOv := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R' Q' hsrc
    have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
        (S'.family.test q).geometry.room sign j = (S0'.family.test q).geometry.room sign j :=
      (S0'.family.test q).weaken_room_of_backstep hOv rfl sign j
    have floor' : S'.StartFloor := hFloor.mono fun q hq =>
      hq.trans ((S0'.family.test q).commonStart_le_weakenCut hOv)
    have phase' : UniformHorizontalPhase S'.family := by
      unfold UniformHorizontalPhase
      simp only [rooms]
      exact hPhase
    refine ⟨S', monomialSelectedOfBase_exact C D γ scaleCoeff scaleRep S0' RN hGrowth
        hsrcNext hsrc hjoins hside hExact,
      floor', ?_, ?_, hClock, phase',
      monomialSelectedOfBase_certified C D γ scaleCoeff scaleRep S0' RN hGrowth
        hsrcNext hsrc hjoins hside hCert,
      monomialSelectedOfBase_growthAt C D γ scaleCoeff scaleRep S0' RN hGrowth
        hsrcNext hsrc hjoins hside
        (fun L hL => displayedFactorDemand_growthExtension_next C D γ scaleCoeff scaleRep Q R' L hL),
      ?_⟩
    · intro q
      obtain ⟨hp, ha, hl, hj⟩ := hSuccessor q
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htests q]
        change SamePacketPath (S0.family.test q) (S0'.family.test q)
        exact hp
      · rw [htests q]
        change (S0'.family.test q).workingAnchor = (S0.family.test q).workingAnchor + shift
        exact ha
      · change (S0'.evaluation q).lift = (S.evaluation q).lift
        exact hl.trans (hlifts q).symm
      · intro sign j hjR
        have hjQ : j ∈ Q.retainedJoins := by
          simpa only [hR, displayedMergeRequest] using hjR
        rw [htests q, rooms, oldRooms]
        exact hj sign j hjQ
    · intro e he
      obtain ⟨e0, he0, heq⟩ := hImage.2.2 e he
      obtain ⟨e1, he1, h01⟩ := hExpressions e0 he0
      exact ⟨e1, he1, heq.trans h01⟩
    · intro q sign j
      rw [htests q, rooms, oldRooms]
      exact hDomains q sign j

end Hilbert16.EliminationCenterPackages
