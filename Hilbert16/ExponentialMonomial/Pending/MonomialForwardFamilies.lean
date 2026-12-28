import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BackgroundFitTransport
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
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
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.BackgroundTransitionUsesBudget
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepenedBudget
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceNewItemDomains
import Hilbert16.ExponentialMonomial.Pending.DisplayedUseOrigins
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.FactorDemandNext
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.MainUseOrigin
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.NextRequestRoomFit
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceBoxesExtension
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceBoxesMerge
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceLabelsMergeSubset
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceWithRoomGrowth
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # Forward family clauses of the displayed monomial -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform family controls transport along a refinement with the same backstep: the
start and path bounds read the backstep. -/
private def uniformFamilyControls_weaken {R O : PacketRequest m n k b}
    {A : ControlledPacketTests F b O ℕ} (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hb : R.backstep = O.backstep) (c : UniformFamilyControls A) :
    UniformFamilyControls (A.weaken h htaylor) :=
  { c with
    start_bound := fun q => by
      rw [hb]
      exact ((A.test q).weaken_commonStart_of_backstep h hb).le.trans (c.start_bound q)
    path_bound := fun q => by rw [hb]; exact c.path_bound q }

/-- The displayed family over a base family at the displayed request `Rd`: each member is the
displayed history over the member's base history, with the base request `R0`, the base growth
and the base side weight. The family and its evaluations are the base ones, transported along
the displayed core (`displayedMergeRequest_refines_right`, `displayedEvaluationOfBase`), and its
bounds are the displayed bounds of the base bounds. -/
private noncomputable def monomialSelectedOfBase (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R0 Rd : PacketRequest m n k b}
    (S0 : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R0)
    (Lg : PacketRequest m n k b)
    (hG : S0.GrowthAt Lg D.uniform_forward_anchors.growthBound)
    (hLg : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).GrowthExtension Lg)
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines R0)
    (hjoins : R0.retainedJoins = Rd.retainedJoins)
    (hside : displayedSideNeed F C γ scaleCoeff Rd
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep Rd)) ≤
        R0.minimumSideWeight) :
    SelectedHistoryFamily (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant
      (displayedMergeRequest F C γ scaleCoeff scaleRep Rd R0) :=
  let hist : ℕ → DisplayedHistory C D γ scaleCoeff scaleRep := fun q =>
    { request := Rd
      baseHistory := S0.history q
      source_refines := by rw [S0.request q]; exact h_src
      joins_eq := by rw [S0.request q]; exact hjoins
      growth := ((hG (displayedSourceRequest F C γ scaleCoeff scaleRep Rd) hLg).2 q)
      side := by rw [S0.request q]; exact hside }
  { family := S0.family.weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd R0 h_src) rfl
    evaluation := fun q => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (S0.evaluation q)
    bounds := Classical.choose (displayedDifferentiatedBounds_exists C γ scaleCoeff scaleRep h_src ℕ
      S0.family S0.evaluation S0.bounds _
      (hG (displayedSourceRequest F C γ scaleCoeff scaleRep Rd) hLg).1 hside)
    history := hist
    request := fun q => by
      show displayedMergeRequest F C γ scaleCoeff scaleRep Rd (D.availability.state (S0.history q)).request = _
      rw [S0.request q]
    tests := fun q => packetTest_weaken_heq (S0.request q)
      (by
        change displayedMergeRequest F C γ scaleCoeff scaleRep Rd (D.availability.state (S0.history q)).request =
          displayedMergeRequest F C γ scaleCoeff scaleRep Rd R0
        rw [S0.request q])
      (S0.tests q)
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd
        (D.availability.state (S0.history q)).request
        (by rw [S0.request q]; exact h_src))
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd R0 h_src)
    lifts := fun q => S0.lifts q
    forward := S0.forward
    clock_split := S0.clock_split
    controls := uniformFamilyControls_weaken
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd R0 h_src) rfl rfl S0.controls
    anchors_far := S0.anchors_far
    rate := fun q i u hu => S0.rate q i u (((S0.family.test q).commonStart_le_weakenCut
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd R0 h_src)).trans_lt hu) }


/-- A sitting merged request has its prepared demands and controls below the
same certifying base request. -/
private theorem displayedSource_merge_growthExtension
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)).GrowthExtension Q := by
  have hl := (displayedSourceLabels_merge_subset F C γ scaleCoeff scaleRep R Q).trans hRQ.1
  have hd := hRQ.2.2.1
  have hu := hRQ.2.2.2.1
  have ht := hRQ.2.2.2.2.2.2.1
  have hroom := displayedSourceBoxes_merge F C γ scaleCoeff scaleRep R Q hRQ
  refine ⟨⟨hl, subset_rfl, hd,
    fun u h => hu u (displayedSourceUses_merge_subset F C γ scaleCoeff scaleRep R Q u h),
    le_rfl, fun _ => le_rfl, ht, subset_rfl, le_rfl, le_rfl, le_rfl,
    ?_, ?_, fun _ h => h⟩, rfl, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hroom.1]
  · rw [hroom.2]


/-- A displayed selection over a certified base family carries the transported
certificate at the factor demand of each smaller request. -/
private theorem monomialSelectedOfBase_certified (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R0 Rd : PacketRequest m n k b}
    (S0 : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R0)
    (Lg : PacketRequest m n k b)
    (hG : S0.GrowthAt Lg D.uniform_forward_anchors.growthBound)
    (hLg : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).GrowthExtension Lg)
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines R0)
    (hjoins : R0.retainedJoins = Rd.retainedJoins)
    (hside : displayedSideNeed F C γ scaleCoeff Rd
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep Rd)) ≤
        R0.minimumSideWeight)
    (hcert : D.uniform_forward_anchors.certified R0 S0) :
    D.uniform_forward_anchors.TransportCertificate
      (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
      D.uniform_forward_anchors.rateConstant
      (fun L => displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))
      (displayedMergeRequest F C γ scaleCoeff scaleRep Rd R0)
      (monomialSelectedOfBase C D γ scaleCoeff scaleRep S0 Lg hG hLg h_src hjoins hside) := by
  refine ⟨⟨R0, S0, ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩,
    fun e he => ⟨e, he, rfl⟩⟩, hcert⟩, ?_⟩
  intro L hL
  exact displayedLabelGrowth_ofMerge F C γ scaleCoeff scaleRep h_src ℕ
    S0.family S0.evaluation _ L hL
    (D.uniform_forward_anchors.certified_growth R0 S0 hcert _
      (displayedFactorDemand_growthExtension_merge C γ scaleCoeff scaleRep h_src hL))


/-- Caller growth of a base selection transports on its family and on each
of its selected states through the same fixed factor demand. -/
private theorem monomialSelectedOfBase_growthAt (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R0 Rd : PacketRequest m n k b}
    (S0 : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R0)
    (Lg : PacketRequest m n k b)
    (hG : S0.GrowthAt Lg D.uniform_forward_anchors.growthBound)
    (hLg : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).GrowthExtension Lg)
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines R0)
    (hjoins : R0.retainedJoins = Rd.retainedJoins)
    (hside : displayedSideNeed F C γ scaleCoeff Rd
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep Rd)) ≤
        R0.minimumSideWeight)
    (hDemand : ∀ L, L.GrowthExtension Rd →
      (displayedFactorDemand C γ L).GrowthExtension Lg) :
    (monomialSelectedOfBase C D γ scaleCoeff scaleRep S0 Lg hG hLg h_src hjoins hside).GrowthAt
      Rd (fun L => displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L))) := by
  intro L hL
  obtain ⟨hF, hstates⟩ := hG _ (hDemand L hL)
  have hlabels {W : PacketRequest m n k b}
      (source : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines W) :
      L.labels ⊆ (displayedMergeRequest F C γ scaleCoeff scaleRep Rd W).labels :=
    hL.refines.1.trans (displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep Rd W source).1
  refine ⟨displayedLabelGrowth_ofFactorDemand F C γ scaleCoeff scaleRep (R := Rd) h_src ℕ
    S0.family S0.evaluation _ L (hlabels h_src) hF, fun q => ?_⟩
  have native : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines
      (D.availability.state (S0.history q)).request := by
    rw [S0.request q]
    exact h_src
  exact displayedLabelGrowth_ofFactorDemand F C γ scaleCoeff scaleRep
    (R := Rd) (Q := (D.availability.state (S0.history q)).request)
    native Unit
    (D.availability.state (S0.history q)).family
    (D.availability.state (S0.history q)).evaluation _ L (hlabels native) (hstates q)


/-- A transported selection has the tests and lifts of its common base
selection, weakened to its displayed sitting request. -/
private theorem monomialSourceFamily
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (S : SelectedHistoryFamily (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant R)
    (S0 : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Q)
    (hImage : S0.ImageAlong DisplayedHistory.baseHistory S) :
    ∃ (href : R.Refines Q) (hTaylor : R.taylorOrder = Q.taylorOrder),
      (∀ q, S.family.test q = (S0.family.weaken href hTaylor).test q) ∧
      ∀ q, (S.evaluation q).lift = (S0.evaluation q).lift := by
  have hbaseReq : ∀ q, (D.availability.state (S.history q).baseHistory).request = Q := by
    intro q
    rw [hImage.1 q, S0.request q]
  have hsrc : (displayedSourceRequest F C γ scaleCoeff scaleRep (S.history 0).request).Refines Q := by
    rw [← hbaseReq 0]
    exact (S.history 0).source_refines
  have href : R.Refines Q := by
    rw [← S.request 0]
    change (displayedMergeRequest F C γ scaleCoeff scaleRep (S.history 0).request
      (D.availability.state (S.history 0).baseHistory).request).Refines Q
    rw [hbaseReq 0]
    exact displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep _ Q hsrc
  have hTaylor : R.taylorOrder = Q.taylorOrder := by
    rw [← S.request 0]
    change (D.availability.state (S.history 0).baseHistory).request.taylorOrder = _
    rw [hbaseReq 0]
  refine ⟨href, hTaylor, fun q => ?_, fun q => ?_⟩
  · apply eq_of_heq
    apply (S.tests q).symm.trans
    exact packetTest_weaken_heq (hbaseReq q) (S.request q)
      (by rw [hImage.1 q]; exact S0.tests q)
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
        (S.history q).request (D.availability.state (S.history q).baseHistory).request
        (S.history q).source_refines) href
  · apply (S.lifts q).symm.trans
    change ((D.availability.state (S.history q).baseHistory).evaluation ()).lift = _
    rw [hImage.1 q]
    exact S0.lifts q


private theorem forwardFactorUseList {T : Type}
    (C : PacketCore T F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {u : PacketDomainUse m} {U : Set (ComplexSpace n)} (background : u.backgroundNode ≠ none)
    (domain : U ∈ displayedUseLists F C γ scaleCoeff scaleRep u) :
    U ∈ displayedFactorUseDomains F C γ scaleCoeff scaleRep u := by
  simpa only [displayedUseLists, displayedMainUseDomains, taylorFactorUsesAt, if_neg background,
    List.flatMap_nil, List.append_nil] using domain

/-- The caller item supplies the domain list of its generated source use. -/
private theorem forwardSourceUseList_newItemDomain
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R R' : PacketRequest m n k b} (u : PacketDomainUse m)
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff R')
    (hnew : u ∉ displayedSourceUses F C γ scaleCoeff R)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ displayedUseLists F C γ scaleCoeff scaleRep u) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R' U := by
  rcases displayedSourceUse_origin F C γ scaleCoeff hu hnew with main | labels | occurrences
  · exact displayedMainUse_newItemDomain F C γ scaleCoeff scaleRep R R' main.1 main.2 hU
  · obtain ⟨x, hx, hxnew, factor⟩ := labels
    have domain := forwardFactorUseList C γ scaleCoeff scaleRep (taylorFactorUses_background C γ x factor) hU
    apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hx hxnew
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨u, factor, domain⟩)))
  · obtain ⟨v, hv, hvnew, factor⟩ := occurrences
    have domain := forwardFactorUseList C γ scaleCoeff scaleRep (taylorFactorUsesAt_sameOwner C γ v factor).2.2 hU
    exact displayedMainUse_newItemDomain F C γ scaleCoeff scaleRep R R' hv hvnew
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, factor, domain⟩)))

/-- New item domains of a reached merge are paid at the caller, once the
sitting request already contains its own prepared labels and uses. -/
private theorem forwardMerge_newItemDomain
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R R' Q : PacketRequest m n k b)
    (hlabels : displayedOutputLabels F C γ scaleCoeff R ⊆ R.labels)
    (huses : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R, u ∈ R.domainUses)
    {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep)
      R (displayedMergeRequest F C γ scaleCoeff scaleRep R' Q) U) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R' U := by
  rcases hU with ⟨t, ht, hnt, hU⟩ | ⟨p, hp, hnp, hU⟩ | ⟨u, hu, hnu, hU⟩
  · exact Or.inl ⟨t, ht, hnt, hU⟩
  · exact displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hp
      (fun h => hnp (hlabels h)) hU
  · exact forwardSourceUseList_newItemDomain F C γ scaleCoeff scaleRep u hu
      (fun h => hnu (huses u h)) hU


/-- A terminal use cannot be created by changing an earlier label to its own band. -/
private theorem terminal_not_ownBand {u : PacketDomainUse m} {us : List (PacketDomainUse m)}
    (hterm : u.label.1 = Fin.last m) : u ∉ ownBandUses us := by
  intro hu
  have hown := (ownBand_own hu).1
  have hlt := u.owner.isLt
  have hval : u.label.1.val = m := congrArg Fin.val hterm
  omega

/-- The ball listed for a main terminal use lies in its displayed coefficient domain. -/
private theorem forwardUseBall_terminal
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) (hnone : u.backgroundNode = none)
    (hterm : u.label.1 = Fin.last m) :
    displayedUseBall F C γ scaleCoeff scaleRep u ⊆
      ((displayedCore F C γ scaleCoeff scaleRep).coefficient u.sign
        (u.label.terminalExponent hterm)).domain := by
  have hval : u.label.1.val = m := congrArg Fin.val hterm
  have hopen := displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u
  have hmem := contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u
  have hpos := canonicalRadius_pos hopen hmem
  have hs : displayedUseBall F C γ scaleCoeff scaleRep u ⊆
      displayedTerminalUseDomain F C γ scaleCoeff scaleRep u :=
    (Metric.ball_subset_ball (by unfold displayedUseRadius; linarith)).trans
      (ball_half_canonicalRadius_subset hopen hmem)
  have hexp : castLeaf u.label hval = u.label.terminalExponent hterm := by
    funext i
    exact congrArg u.label.2 (Fin.ext rfl)
  change displayedUseBall F C γ scaleCoeff scaleRep u ⊆
    (displayedCoeff F C γ scaleCoeff scaleRep u.sign (u.label.terminalExponent hterm)).domain
  simp only [displayedTerminalUseDomain, hnone, dif_pos hval] at hs
  rw [hexp] at hs
  exact hs

/-- Every newly forced terminal source use has its displayed main coefficient
paid by the caller room guard, including the deepened background children. -/
private theorem forwardSourceUse_terminalRoomFit
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R R' : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (huses : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R, u ∈ R.domainUses)
    (hfit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom O) R')
    (u : PacketDomainUse m) (hu : u ∈ displayedSourceUses F C γ scaleCoeff R')
    (hnew : u ∉ R.domainUses) (hterm : u.label.1 = Fin.last m) :
    closure O.larger ⊆ ((displayedCore F C γ scaleCoeff scaleRep).coefficient u.sign
      (u.label.terminalExponent hterm)).domain := by
  have hnotSource : u ∉ displayedSourceUses F C γ scaleCoeff R :=
    fun h => hnew (huses u h)
  by_cases hnone : u.backgroundNode = none
  · apply Set.Subset.trans ?_ (forwardUseBall_terminal F C γ scaleCoeff scaleRep u hnone hterm)
    apply hfit.2.2
    apply forwardSourceUseList_newItemDomain F C γ scaleCoeff scaleRep u hu hnotSource
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · have hdepth : u.label.1.val = m := congrArg Fin.val hterm
    rcases displayedSourceUse_origin F C γ scaleCoeff hu hnotSource with main | labels | occurrences
    · rcases displayedMainUse_new_origin F C γ scaleCoeff u main.1 main.2 with transition | direct | label
      · obtain ⟨t, ht, htnew, fromT⟩ := transition
        have deep : u ∈ backgroundTransitionUses C γ (displayedDeepened C γ t) := by
          rcases List.mem_append.mp fromT with original | deep
          · rcases List.mem_append.mp original with main | background
            · exfalso
              apply hnone
              unfold transitionUses at main
              rcases List.mem_cons.mp main with rfl | child
              · rfl
              · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
                rfl
            · exact backgroundTransitionUses_budget_mono C γ t
                (B := (displayedDeepened C γ t).budget) (displayedDeepened_budget_ge C γ t) background
          · exact deep
        have listed : ((displayedCore F C γ scaleCoeff scaleRep).coefficient u.sign
            (u.label.terminalExponent hterm)).domain ∈
              displayedDeepBackgroundTerminalDomains F C γ scaleCoeff scaleRep t := by
          refine List.mem_flatMap.mpr ⟨u, deep, ?_⟩
          rw [dite_eq_left hterm]
          exact List.mem_singleton.mpr rfl
        exact hfit.2.2 _ (Or.inl ⟨t, ht, htnew, List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ listed)))⟩)
      · exact hfit.1 u.sign _ hterm (Or.inr (Or.inl ⟨u, direct.1, direct.2, rfl, rfl⟩))
      · obtain ⟨x, _, _, fromX⟩ := label
        exact (terminal_not_ownBand hterm fromX).elim
    · obtain ⟨x, _, _, factor⟩ := labels
      have own := (taylorFactorUses_own C γ x factor).1
      omega
    · obtain ⟨v, _, _, factor⟩ := occurrences
      unfold taylorFactorUsesAt at factor
      split_ifs at factor
      · obtain ⟨w, used, rfl⟩ := List.mem_map.mp factor
        have own := (taylorFactorUses_own C γ (v.sign, v.label) used).1
        have depth : w.label.1.val = m := hdepth
        have lt := w.owner.isLt
        omega
      · exact (List.not_mem_nil factor).elim


/-- The caller guard pays every displayed item forced into the reached merge;
its extra ordinary requirements are supplied by the base room guard. -/
private theorem forwardMerge_roomFit
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R R' Q : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (hlabels : displayedOutputLabels F C γ scaleCoeff R ⊆ R.labels)
    (huses : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R, u ∈ R.domainUses)
    (hfit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom O) R')
    (hreq : ∀ U ∈ Q.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements →
      closure O.larger ⊆ U) :
    OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom O) (displayedMergeRequest F C γ scaleCoeff scaleRep R' Q) := by
  refine ⟨?_, hreq, ?_⟩
  · intro sign α hterm hnew
    rcases hnew with ⟨hp, hnp⟩ | ⟨u, hu, hnu, hs, hl⟩ | htrans
    · let p := (sign, α)
      have hpnew : p ∉ displayedOutputLabels F C γ scaleCoeff R :=
        fun h => hnp (hlabels h)
      have hball : closure O.larger ⊆
          displayedUseBall F C γ scaleCoeff scaleRep (displayedLabelUse C p) := by
        apply hfit.2.2
        apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hp hpnew
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_singleton_self _
      exact hball.trans (forwardUseBall_terminal F C γ scaleCoeff scaleRep
        (displayedLabelUse C p) rfl hterm)
    · subst sign α
      exact forwardSourceUse_terminalRoomFit F C γ scaleCoeff scaleRep R R' O
        huses hfit u hu hnu hterm
    · exact hfit.1 sign α hterm (Or.inr (Or.inr htrans))
  · intro U hU
    exact hfit.2.2 U
      (forwardMerge_newItemDomain F C γ scaleCoeff scaleRep
        (R.withRoom O) R' Q hlabels huses hU)


/-- Aimed selections retain the base tests and their slow ordinary profiles. -/
private theorem monomialAimed (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    CertifiedAimedGrowthClause (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant
      (fun L => displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))
      (D.uniform_forward_anchors.TransportCertificate
        (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
        D.uniform_forward_anchors.rateConstant
        (fun L => displayedGrowthTransport F C γ scaleCoeff L
          (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))) := by
  intro p M R T hT
  let RB := displayedBaseRequest F C γ scaleCoeff scaleRep D R
  let TB := displayedBaseTargets F C D γ scaleCoeff scaleRep R T
  obtain ⟨σ, lead, S0, hσ, hlead, hfar, hanchor, hinput, hlift, hslow, hconstraint,
      hcert, hG, hprofile⟩ := D.uniform_forward_anchors.forward_families.aimed p M RB TB hT
  have hsrcBase := displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R
  have hsrc := hsrcBase.refines.trans (D.plan RB).refines
  have hjoins : (D.plan RB).working.retainedJoins = R.retainedJoins :=
    D.availability.initial_joins RB
  have hside := (displayedSideNeed_le_base F C γ scaleCoeff scaleRep D R).trans
    (D.plan RB).refines.2.2.2.2.1
  let S := monomialSelectedOfBase C D γ scaleCoeff scaleRep S0 RB hG hsrcBase hsrc hjoins hside
  have hOv := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R (D.plan RB).working hsrc
  have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
      (S.family.test q).geometry.room sign j = (S0.family.test q).geometry.room sign j :=
    (S0.family.test q).weaken_room_of_backstep hOv rfl sign j
  have starts (q : ℕ) : (S.family.test q).geometry.commonStart = (S0.family.test q).geometry.commonStart :=
    (S0.family.test q).weaken_commonStart_of_backstep hOv rfl
  refine ⟨σ, lead, S, hσ, hlead, hfar, hanchor, hinput, hlift, hslow, hconstraint,
    monomialSelectedOfBase_certified C D γ scaleCoeff scaleRep S0 RB hG hsrcBase
      hsrc hjoins hside hcert,
    monomialSelectedOfBase_growthAt C D γ scaleCoeff scaleRep S0 RB hG hsrcBase
      hsrc hjoins hside ?_, (by
        unfold SelectedHistoryFamily.SlowValueOffsetProfile
        simp only [rooms, starts]
        exact hprofile)⟩
  intro L hL
  exact (displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).trans
    ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans hsrcBase)


/-- Probes keep their prescribed finite source list while the caller room is
replaced by the smaller room chosen for the base probes. -/
private theorem monomialProbes (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∀ K : Set (ComplexSpace n), IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
    CertifiedRequestProbeGrowthClause (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant
      (fun L => displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))
      (D.uniform_forward_anchors.TransportCertificate
        (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
        D.uniform_forward_anchors.rateConstant
        (fun L => displayedGrowthTransport F C γ scaleCoeff L
          (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))) K := by
  intro K hKcompact hKnhds A p M R0 hR0
  let AB : PacketRegimeWitness C :=
    { point := A.point
      admissible := A.admissible
      ordinary_converges := A.ordinary_converges
      flag := A.flag
      flag_saturated := A.flag_saturated
      flag_scale := A.flag_scale
      flag_background := A.flag_background }
  let RB := displayedBaseRequest F C γ scaleCoeff scaleRep D R0
  have hRB : RB.retainedJoins = ∅ := hR0
  obtain ⟨room, hopen, hb, hroom⟩ :=
    D.uniform_forward_anchors.forward_families.probes K hKcompact hKnhds AB p M RB hRB
  refine ⟨room, hopen, hb, fun t ht hM => ?_⟩
  obtain ⟨RB1, Q, S0, TB, lead, hRB1, hRB1Q, hQjoins, hQK, htQ, hlead, hfar,
    hanchor, htarget, hinput, hlift, hclose, hconstraint, hcert, hG, hprofile,
    hfree⟩ := hroom t ht hM
  let R1 := R0.withRoom RB1.ordinary
  have hsrcBase := displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R0
  have hsrcRB1 := displayedSourceRequest_withRoom_growthExtension F C γ scaleCoeff scaleRep
    R0 RB1 (hsrcBase.trans hRB1)
  have hsrc := hsrcRB1.refines.trans hRB1Q
  have hjoins : Q.retainedJoins = R1.retainedJoins := hQjoins.trans hR0.symm
  have hbound : D.uniform_forward_anchors.growthBound
      (displayedSourceRequest F C γ scaleCoeff scaleRep R1) =
      D.uniform_forward_anchors.growthBound
        (displayedSourceRequest F C γ scaleCoeff scaleRep R0) :=
    D.uniform_forward_anchors.growthBound_sameShape _ _ ⟨rfl, rfl, rfl, rfl⟩
  have hside : displayedSideNeed F C γ scaleCoeff R1
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R1)) ≤
      Q.minimumSideWeight := by
    rw [hbound]
    exact (displayedSideNeed_le_base F C γ scaleCoeff scaleRep D R0).trans
      (hRB1.refines.trans hRB1Q).2.2.2.2.1
  let S := monomialSelectedOfBase C D γ scaleCoeff scaleRep S0 RB1 hG hsrcRB1
    hsrc hjoins hside
  let T : PacketTargets (displayedCore F C γ scaleCoeff scaleRep)
      (displayedMergeRequest F C γ scaleCoeff scaleRep R1 Q) :=
    { firstBand := TB.firstBand
      firstBand_zero := TB.firstBand_zero
      point := TB.point
      point_admissible := TB.point_admissible
      lift := TB.lift
      lift_real := TB.lift_real
      central := fun q => (TB.lift_real q).symm ▸
        (displayedCore F C γ scaleCoeff scaleRep).realCentral (TB.point q) (TB.point_admissible q)
      logarithm := TB.logarithm
      background := TB.background
      logarithm_real := TB.logarithm_real
      background_real := TB.background_real
      ordinary_range := TB.ordinary_range
      flag := TB.flag
      flag_saturated := TB.flag_saturated
      flag_scale := TB.flag_scale
      flag_background := TB.flag_background }
  have hR0RB1 := (displayedSourceRequest_refines F C γ scaleCoeff scaleRep R0).trans
    (hsrcBase.refines.trans hRB1.refines)
  have hR0R1 : R0.GrowthExtension R1 := by
    refine ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl,
      hR0RB1.2.2.2.2.2.2.2.2.2.2.2.1,
      hR0RB1.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h⟩,
      rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOv := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R1 Q hsrc
  have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
      (S.family.test q).geometry.room sign j = (S0.family.test q).geometry.room sign j :=
    (S0.family.test q).weaken_room_of_backstep hOv rfl sign j
  have starts (q : ℕ) : (S.family.test q).geometry.commonStart = (S0.family.test q).geometry.commonStart :=
    (S0.family.test q).weaken_commonStart_of_backstep hOv rfl
  refine ⟨R1, _, S, T, lead, hR0R1,
    displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R1 Q hsrc,
    hQjoins, hQK, htQ, hlead, hfar, hanchor, htarget, hinput, hlift,
    hclose, hconstraint,
    monomialSelectedOfBase_certified C D γ scaleCoeff scaleRep S0 RB1 hG hsrcRB1
      hsrc hjoins hside hcert,
    monomialSelectedOfBase_growthAt C D γ scaleCoeff scaleRep S0 RB1 hG hsrcRB1
      hsrc hjoins hside ?_, (by
        unfold SelectedHistoryFamily.ValueOffsetProfile
        simp only [rooms, starts]
        exact hprofile), hfree⟩
  intro L hL
  exact (displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).trans
    ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans hsrcRB1)


/-- Exact base states give exact displayed states; the selected bounds may
be chosen to be the bounds carried by each displayed state. -/
private theorem monomialSelectedOfBase_exact (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R0 Rd : PacketRequest m n k b}
    (S0 : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R0)
    (Lg : PacketRequest m n k b)
    (hG : S0.GrowthAt Lg D.uniform_forward_anchors.growthBound)
    (hLg : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).GrowthExtension Lg)
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines R0)
    (hjoins : R0.retainedJoins = Rd.retainedJoins)
    (hside : displayedSideNeed F C γ scaleCoeff Rd
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep Rd)) ≤
        R0.minimumSideWeight)
    (hexact : S0.Exact) :
    (monomialSelectedOfBase C D γ scaleCoeff scaleRep S0 Lg hG hLg h_src hjoins hside).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hexact q
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep Rd R0
  let A := S0.family.weaken
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd R0 h_src) rfl
  let E := fun q => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (S0.evaluation q)
  let K := D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep Rd)
  let liftState (X : PacketPathState C)
      (hs : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines X.request)
      (hg : PacketLabelGrowth X.family X.evaluation
        (displayedSourceRequest F C γ scaleCoeff scaleRep Rd) K)
      (hw : displayedSideNeed F C γ scaleCoeff Rd K ≤ X.request.minimumSideWeight) :
      PacketPathState (displayedCore F C γ scaleCoeff scaleRep) :=
    { request := displayedMergeRequest F C γ scaleCoeff scaleRep Rd X.request
      family := X.family.weaken
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep Rd X.request hs) rfl
      evaluation := fun u => displayedEvaluationOfBase F C γ scaleCoeff scaleRep hs (X.evaluation u)
      bounds := (displayedDifferentiatedBounds_exists C γ scaleCoeff scaleRep hs Unit
        X.family X.evaluation X.bounds K hg hw).choose }
  let hd := (monomialSelectedOfBase C D γ scaleCoeff scaleRep S0 Lg hG hLg h_src hjoins hside).history q
  change ∃ B' : DifferentiatedPacketBounds (A.reindex (fun _ : Unit => q)) (fun _ => E q),
    liftState (D.availability.state (S0.history q)) hd.source_refines hd.growth hd.side =
      { request := W, family := A.reindex (fun _ : Unit => q),
        evaluation := fun _ => E q, bounds := B' }
  have transport : ∀ (X : PacketPathState C),
      X = { request := R0, family := S0.family.reindex (fun _ : Unit => q), evaluation := fun _ => S0.evaluation q, bounds := B } →
      ∀ (hs : (displayedSourceRequest F C γ scaleCoeff scaleRep Rd).Refines X.request)
        (hg : PacketLabelGrowth X.family X.evaluation
          (displayedSourceRequest F C γ scaleCoeff scaleRep Rd) K)
        (hw : displayedSideNeed F C γ scaleCoeff Rd K ≤ X.request.minimumSideWeight),
      ∃ B' : DifferentiatedPacketBounds (A.reindex (fun _ : Unit => q)) (fun _ => E q),
        liftState X hs hg hw =
          { request := W, family := A.reindex (fun _ : Unit => q),
            evaluation := fun _ => E q, bounds := B' } := by
    intro X hX hs hg hw
    subst X
    exact ⟨_, rfl⟩
  exact transport _ hB hd.source_refines hd.growth hd.side

/-- At a displayed history, a later request which fits the displayed room keeps
its box, and the next native request is a later request of the base state which
keeps its held demands and fits its ordinary room.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–158,288–304. -/
private theorem displayedNativeNext_fits (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (H : DisplayedHistory C D γ scaleCoeff scaleRep) {R Q R' : PacketRequest m n k b}
    (hbase : (D.availability.state H.baseHistory).request = Q) (working : H.workingRequest = R)
    (hLater : LaterRequestExtension R R') (held : HeldDemandsKept R R')
    (hfit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep) (R.withRoom R'.ordinary) R') :
    ((displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.smaller = R'.ordinary.smaller ∧
      (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.larger = R'.ordinary.larger) ∧
    LaterRequestExtension Q (displayedNextRequest C D γ scaleCoeff scaleRep Q R') ∧
    HeldDemandsKept Q (displayedNextRequest C D γ scaleCoeff scaleRep Q R') ∧
    OrdinaryRoomFits C
      (Q.withRoom (displayedNextRequest C D γ scaleCoeff scaleRep Q R').ordinary)
      (displayedNextRequest C D γ scaleCoeff scaleRep Q R') := by
  have hR : R = displayedMergeRequest F C γ scaleCoeff scaleRep H.request Q := by
    rw [← hbase]
    exact working.symm
  have hsrc0 : (displayedSourceRequest F C γ scaleCoeff scaleRep H.request).Refines Q := by
    rw [← hbase]
    exact H.source_refines
  have hsit : (displayedSourceRequest F C γ scaleCoeff scaleRep R).GrowthExtension Q := by
    rw [hR]
    exact displayedSource_merge_growthExtension F C γ scaleCoeff scaleRep _ Q hsrc0
  have hroom :
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.smaller = R.ordinary.smaller ∧
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger = R.ordinary.larger := by
    simpa only [hR, displayedMergeRequest] using displayedSourceBoxes_merge F C γ scaleCoeff scaleRep
      H.request Q hsrc0
  have hnewroom := displayedSourceBoxes_of_extension F C γ scaleCoeff scaleRep
    R R' hroom hLater.1 hfit
  have hLaterN : LaterRequestExtension Q (displayedNextRequest C D γ scaleCoeff scaleRep Q R') := by
    have h := displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep H R' (working.symm ▸ hLater)
    rw [hbase] at h
    exact h
  have hheldN : HeldDemandsKept Q (displayedNextRequest C D γ scaleCoeff scaleRep Q R') := by
    have h := displayedNextRequest_held H (working.symm ▸ held)
    rw [hbase] at h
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
  refine ⟨hnewroom, hLaterN, hheldN, ?_⟩
  change OrdinaryRoomFits C
    (Q.withRoom (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary)
    (displayedNextRequest C D γ scaleCoeff scaleRep Q R')
  have h := displayedNextRequest_roomFit C D γ scaleCoeff scaleRep Q R' R'.ordinary hbaseFit
  simpa only [OrdinaryRoomFits, PacketRequest.withRoom, PacketRequest.NewLabel,
    PacketRequest.NewItemDomain, hnewroom.2] using h

/-- A displayed same-path rebase is the rebase of its certified common base
family, with the displayed source demands and the finite output guard. -/
private theorem monomialRebase (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    CertifiedRebaseClause (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant
      (fun L => displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))
      (D.uniform_forward_anchors.TransportCertificate
        (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
        D.uniform_forward_anchors.rateConstant
        (fun L => displayedGrowthTransport F C γ scaleCoeff L
          (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))) := by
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
  have hclosedLabels : displayedOutputLabels F C γ scaleCoeff R ⊆ R.labels := by
    rw [hR, displayedOutputLabels_merge]
    exact Finset.Subset.rfl
  have hclosedUses : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R, u ∈ R.domainUses := by
    simpa only [hR, displayedMergeRequest, displayedSourceRequest] using displayedSourceUses_merge_subset F C γ scaleCoeff scaleRep
      (S.history 0).request Q
  let RN := displayedNextRequest C D γ scaleCoeff scaleRep Q R'
  obtain ⟨hnewroom, hLaterN, hheldN, hnextFit⟩ := displayedNativeNext_fits C D γ scaleCoeff scaleRep
    (S.history 0) hbase0 (S.request 0) hLater held hfit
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
    D.uniform_forward_anchors.forward_families.rebase Q S0 hcert RN hLaterN hheldN hbaseVal hnextFit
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
  · obtain ⟨S0', hExact, hFloor, hSuccessor, hExpressions, hClock, hPhase, hCert, hGrowth⟩ :=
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
        (fun L hL => displayedFactorDemand_growthExtension_next C D γ scaleCoeff scaleRep Q R' L hL)⟩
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


/- For growth at the sitting merged request, use only
`displayedFactorDemand C γ L`: the old uses and the factors of `L.labels`.
`displayedFactorDemand_growthExtension_merge` puts that demand below the
certifying base request. Read the base certificate at its own constant there,
then use `displayedLabelGrowth_ofMerge`. The caller-growth certificates of
produced and successor histories use the corresponding factor-demand
production and next-growth lemmas. No source request is prepared twice.
Source: 03-separation.tex:91–105; 04-calculus.tex:299–306,315–354. -/

/-- The family clauses of the displayed monomial packet.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374; 04-calculus.tex:288–354. -/
theorem monomial_forwardFamilies (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ForwardFamilyClauses (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant
      (fun L => displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound
          (displayedFactorDemand C γ L)))
      (D.uniform_forward_anchors.TransportCertificate
        (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
        D.uniform_forward_anchors.rateConstant
        (fun L => displayedGrowthTransport F C γ scaleCoeff L
          (D.uniform_forward_anchors.growthBound
            (displayedFactorDemand C γ L)))) := by
  refine ⟨?_, monomialProbes C D γ scaleCoeff scaleRep,
    monomialAimed C D γ scaleCoeff scaleRep, monomialRebase C D γ scaleCoeff scaleRep⟩
  intro R S hS R' hLater held hOrd hfit hbackground
  have hval : ∀ q sign (j : Fin m) z,
      z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
    intro q sign j z hz
    rw [hOrd]
    exact ((S.family.test q).room_ordinary_range hz).2
  have hfit' : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom R'.ordinary) R' := by
    simpa only [hOrd, PacketRequest.withRoom] using hfit
  have hbackground' : BackgroundRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (R.withRoom R'.ordinary) R' := by
    simpa only [hOrd, PacketRequest.withRoom] using hbackground
  have h := monomialRebase C D γ scaleCoeff scaleRep R S hS R' hLater held hval hfit' hbackground'
  simpa only [hOrd, PacketRequest.withRoom] using h

/-- The room certificate of the native family pays the terminal backgrounds of
its displayed image. Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–304. -/
theorem monomial_certifiedBackground (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {rateConstant : ℝ} {growthBound : PacketRequest m n k b → ℝ} {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (monomialAvailability C D γ scaleCoeff scaleRep) rateConstant R}
    (certified : D.uniform_forward_anchors.TransportCertificate
      (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
      rateConstant growthBound R S) :
    BackgroundRoomFits (displayedCore F C γ scaleCoeff scaleRep)
      (PacketRequest.empty R.ordinary) R := by
  obtain ⟨⟨Q, S0, image, native⟩, _⟩ := certified
  have hQ : (D.availability.state (S.history 0).baseHistory).request = Q := by
    rw [image.1 0, S0.request 0]
  have hR : R = displayedMergeRequest F C γ scaleCoeff scaleRep (S.history 0).request Q := by
    rw [← hQ]
    exact (S.request 0).symm
  have source : (displayedSourceRequest F C γ scaleCoeff scaleRep (S.history 0).request).Refines Q := by
    rw [← hQ]
    exact (S.history 0).source_refines
  have listed := (displayedSourceRequest_refines F C γ scaleCoeff scaleRep (S.history 0).request).trans source
  rw [hR]
  exact backgroundRoomFits_of_source (C := C) (Y := Q) rfl subset_rfl
    (D.uniform_forward_anchors.certified_background Q S0 native) listed.2.2.2.2.2.2.1 source.2.2.2.1

/-- The terminal backgrounds of a later request which keeps the held demands of
a displayed family and fits its ordinary room converge in that room: the next
native request lists its transitions and uses.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–304. -/
theorem monomial_certifiedBackground_later (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {rateConstant : ℝ} {growthBound : PacketRequest m n k b → ℝ} {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (monomialAvailability C D γ scaleCoeff scaleRep) rateConstant R}
    (certified : D.uniform_forward_anchors.TransportCertificate
      (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
      rateConstant growthBound R S)
    {R' : PacketRequest m n k b} (later : LaterRequestExtension R R') (held : HeldDemandsKept R R')
    (fit : OrdinaryRoomFits (displayedCore F C γ scaleCoeff scaleRep) (R.withRoom R'.ordinary) R') :
    BackgroundRoomFits (displayedCore F C γ scaleCoeff scaleRep) (R.withRoom R'.ordinary) R' := by
  obtain ⟨⟨Q, S0, image, native⟩, _⟩ := certified
  have hQ : (D.availability.state (S.history 0).baseHistory).request = Q := by
    rw [image.1 0, S0.request 0]
  have hR : R = displayedMergeRequest F C γ scaleCoeff scaleRep (S.history 0).request Q := by
    rw [← hQ]
    exact (S.request 0).symm
  obtain ⟨room, laterN, heldN, fitN⟩ := displayedNativeNext_fits C D γ scaleCoeff scaleRep
    (S.history 0) hQ (S.request 0) later held fit
  have inside : R'.ordinary.larger ⊆ Q.ordinary.larger := by
    rcases later.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, large, _⟩
    simpa only [hR, displayedMergeRequest] using large
  have listed := (displayedSourceRequest_refines F C γ scaleCoeff scaleRep R').trans
    (displayedSource_growthExtension_next C D γ scaleCoeff scaleRep Q R').refines
  refine backgroundRoomFits_of_prepared (C := C) (Y := Q)
    (B := displayedNextRequest C D γ scaleCoeff scaleRep Q R') rfl (closure_mono inside)
    (D.uniform_forward_anchors.certified_background Q S0 native) ?_
    listed.2.2.2.2.2.2.1 listed.2.2.2.1
  have prepared := D.uniform_forward_anchors.certified_background_later Q S0 native _ laterN heldN fitN
  change BackgroundRoomFits C
    (Q.withRoom (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary) _ at prepared
  simpa only [BackgroundRoomFits, NewBackgroundLabel, PacketRequest.ActivatesBackgroundTransition,
    PacketRequest.withRoom, room.2] using prepared

end Hilbert16.ExponentialMonomial
