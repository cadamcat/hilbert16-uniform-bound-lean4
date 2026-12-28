import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RaisedOverlay
import Hilbert16.Retest.FormalArray
/-! # Forward family clauses of the derivative packet -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The join of a base request with a prepared later request, on the prepared room.
The numerical controls and the new items are those of the join; the ordinary room is the
prepared request's, which contains the family's values once the leaf cuts are idle. -/
private def keepRoomJoin (Q S' : PacketRequest m n k b) : PacketRequest m n k b :=
  { laterWordRequestJoin Q S' with ordinary := S'.ordinary }

@[simp] private theorem keepRoomJoin_ordinary (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').ordinary = S'.ordinary := rfl

@[simp] private theorem keepRoomJoin_retainedJoins (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').retainedJoins = S'.retainedJoins := rfl

@[simp] private theorem keepRoomJoin_labels (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').labels = Q.labels ∪ S'.labels := rfl

@[simp] private theorem keepRoomJoin_derivatives (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').derivatives = Q.derivatives ∪ S'.derivatives := rfl

@[simp] private theorem keepRoomJoin_domainUses (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').domainUses = Q.domainUses ++ S'.domainUses := rfl

@[simp] private theorem keepRoomJoin_transitions (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').transitions = Q.transitions ++ S'.transitions := rfl

@[simp] private theorem keepRoomJoin_requirements (Q S' : PacketRequest m n k b) :
    (keepRoomJoin Q S').ordinaryDomainRequirements =
      Q.ordinaryDomainRequirements ++ S'.ordinaryDomainRequirements := rfl

/-- A later extension into the prepared-room join. The room inclusions are the prepared
request's, in place of the shrunk room used by `LaterRequestExtension.of_controlsLoose`.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
private theorem laterExtension_onPreparedRoom {W Q R' S' : PacketRequest m n k b}
    (hWQ : W.NumericalControlsSame Q) (hS'R' : RequestControlsLoose S' R')
    (hr : LaterRequestExtension W R')
    (hsmall : S'.ordinary.smaller ⊆ Q.ordinary.smaller)
    (hlarge : S'.ordinary.larger ⊆ Q.ordinary.larger) (kept : Q.KeepsJoinedTransitions S') :
    LaterRequestExtension Q (keepRoomJoin Q S') := by
  rcases hr with ⟨hWR, hWR_epsilon, hWR_angular, hWR_safe, hWR_collar, hWR_normalizations, _⟩
  rcases hWR with
    ⟨hlabels, hretained, hderivatives, huses, hside, hepsilon, htransitions,
      hnormalizations, hjet, htaylor, hbackstep, _hsmaller, _hlarger, _⟩
  have hQ_retained : Q.retainedJoins ⊆ S'.retainedJoins := by
    rw [← hWQ.retainedJoins, hS'R'.retainedJoins]
    exact hretained
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.subset_union_left, hQ_retained, Finset.subset_union_left,
      (fun _ hu => List.mem_append_left _ hu), ?_, ?_,
      (fun _ ht => List.mem_append_left _ ht), ?_, ?_, ?_, ?_,
      hsmall, hlarge, fun _ hU => List.mem_append_left _ hU⟩
    · change Q.minimumSideWeight ≤ S'.minimumSideWeight
      rw [← hWQ.minimumSideWeight, hS'R'.minimumSideWeight]
      exact hside
    · intro j
      change S'.maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j
      rw [hS'R'.maximumJoinEpsilon, ← hWQ.maximumJoinEpsilon]
      exact hepsilon j
    · change Q.normalizations ⊆ S'.normalizations
      rw [← hWQ.normalizations, hS'R'.normalizations]
      exact hnormalizations
    · change Q.jetOrder ≤ S'.jetOrder
      exact (le_trans (by rw [← hWQ.jetOrder]; exact hjet) hS'R'.jetOrder)
    · change Q.taylorOrder ≤ S'.taylorOrder
      exact (le_trans (by rw [← hWQ.taylorOrder]; exact htaylor) hS'R'.taylorOrder)
    · change Q.backstep ≤ S'.backstep
      rw [← hWQ.backstep, hS'R'.backstep]
      exact hbackstep
  · intro j hj
    change Q.maximumJoinEpsilon j ≤ S'.maximumJoinEpsilon j
    rw [← hWQ.maximumJoinEpsilon, hS'R'.maximumJoinEpsilon]
    apply hWR_epsilon j
    rw [hWQ.retainedJoins]
    exact hj
  · intro p hp
    change p ∈ S'.angularBufferPowers
    rw [← hWQ.angularBufferPowers] at hp
    rw [hS'R'.angularBufferPowers]
    exact hWR_angular p hp
  · change S'.safeIntervalLength ≤ Q.safeIntervalLength
    rw [hS'R'.safeIntervalLength, ← hWQ.safeIntervalLength]
    exact hWR_safe
  · change Q.collarWindowConstant ≤ S'.collarWindowConstant
    rw [← hWQ.collarWindowConstant, hS'R'.collarWindowConstant]
    exact hWR_collar
  · intro r hr hnot j hj l hlj
    have hrR : r ∈ R'.normalizations := hS'R'.normalizations ▸ hr
    have hnotW : r ∉ W.normalizations := by
      intro hm
      apply hnot
      rw [← hWQ.normalizations]
      exact hm
    have hjW : j ∈ W.retainedJoins := by
      rw [hWQ.retainedJoins]
      exact hj
    exact hWR_normalizations r hrR hnotW j hjW l hlj
  · intro t ht hj
    exact (List.mem_append.mp ht).elim id (fun entry => kept t entry hj)

/-- A room fit at `R` is a room fit at the overlay of `R` on a request that `R` refines.
The overlay keeps `R`'s items and `O`'s room, and `O`'s room is the smaller one. -/
private theorem roomFits_overlay_of_refines {P : PacketCore Tag F n b}
    {R R' O : PacketRequest m n k b} (h : OrdinaryRoomFits P R R') (hRO : R.Refines O) :
    OrdinaryRoomFits P (R.overlay O) R' := by
  obtain ⟨hlab, hreq, hitems⟩ := h
  rcases hRO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, hreqO⟩
  have hroom : closure (R.overlay O).ordinary.larger ⊆ closure R.ordinary.larger :=
    closure_mono (by simpa [PacketRequest.overlay] using hlarger)
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    have hnewR : PacketRequest.NewLabel P R R' sign α := by
      simpa [PacketRequest.NewLabel, PacketRequest.overlay] using hnew
    exact (hroom.trans (hlab sign α hα hnewR))
  · intro U hU hnot
    have hnotR : U ∉ R.ordinaryDomainRequirements := by
      intro hUR
      exact hnot (hreqO U hUR)
    exact hroom.trans (hreq U hU hnotR)
  · intro U hU
    have hUR : PacketRequest.NewItemDomain P R R' U := by
      simpa [PacketRequest.NewItemDomain, PacketRequest.overlay] using hU
    exact hroom.trans (hitems U hUR)

/-- Replacing the ordinary room by itself does not change a request. -/
private theorem withRoom_self (R : PacketRequest m n k b) :
    R.withRoom R.ordinary = R := rfl

/-- Preparation of a raised derivative request cuts the ordinary box into the request's
smaller box: the source plan already does, and preparation only shrinks the box. -/
private theorem derivRaised_prepare_larger_subset_smaller
    (D : PacketData C) (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) :
    (K.evaluationMap.prepare (derivRaised D K R)).ordinary.larger ⊆ R.ordinary.smaller := by
  rcases K.evaluationMap.refines (derivRaised D K R) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hsrc : (derivSrc K R).ordinary.larger ⊆ R.ordinary.smaller :=
    (buildInitialSourcePlan K.core R).ordinary_range
  intro z hz
  exact hsrc (by simpa [derivRaised, PacketRequest.raiseSideWeight] using hlarger hz)

/-- In positive ordinary dimension an ordinary room's larger box does not sit inside its
smaller box: that would make the smaller box a nonempty compact clopen set. -/
private theorem ordinary_larger_not_subset_smaller {n : ℕ} (hn : 0 < n) {b : Space n}
    (O : OrdinaryRoom n b) : ¬ O.larger ⊆ O.smaller := by
  intro hsub
  have hclosed : IsClosed O.smaller := isClosed_of_closure_subset (O.closure_inside.trans hsub)
  have huniv : O.smaller = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, O.smaller_open⟩ ⟨fun j => (b j : ℂ), O.contains_germ⟩
  have hcompact : IsCompact (Set.univ : Set (ComplexSpace n)) := by
    simpa [huniv, closure_univ] using O.compact_closure
  let f : ComplexSpace n → ℝ := fun z => (z ⟨0, hn⟩).re
  have hf : Continuous f := Complex.continuous_re.comp (continuous_apply _)
  have hsurj : Set.range f = Set.univ := by
    ext r
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨fun _ => (r : ℂ), rfl⟩
  have hReal : IsCompact (Set.univ : Set ℝ) := by
    rw [← hsurj, ← Set.image_univ]
    exact hcompact.image hf
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
    (isCompact_univ_iff.mp hReal)

/-- A later request with the same ordinary room does not contain that room's larger box
in the prepared box of its raised derivative request. -/
private theorem sameRoom_larger_not_in_prepared
    (D : PacketData C) (K : DerivativeConstruction C S slot)
    {R R' : PacketRequest m n k b} (hn : 0 < n) (hord : R'.ordinary = R.ordinary) :
    ¬ R.ordinary.larger ⊆
      (K.evaluationMap.prepare (derivRaised D K R')).ordinary.larger := by
  intro h
  have hsmall := derivRaised_prepare_larger_subset_smaller D K R'
  rw [hord] at hsmall
  exact ordinary_larger_not_subset_smaller hn R.ordinary (h.trans hsmall)

/-- The source plan of a request `L` with the labels, uses and transitions of the source plan of
`r` is closed under itself: its labels and uses lie in those of `L`. -/
private theorem sourceClosed_local {Tag : Type} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (r L : PacketRequest m n k b)
    (hLlabels : L.labels = (buildInitialSourcePlan C r).working.labels)
    (hLuses : L.domainUses = (buildInitialSourcePlan C r).working.domainUses)
    (hLtrans : L.transitions = r.transitions) :
    (buildInitialSourcePlan C L).working.labels ⊆ L.labels ∧
      ∀ u ∈ (buildInitialSourcePlan C L).working.domainUses, u ∈ L.domainUses :=
  sourcePlan_closed C r L hLlabels hLuses hLtrans

/-- Ordinary room fits pass to a later request whose new labels, transitions, uses and
requirements are among those of another later request with the same earlier request. -/
private theorem fits_of_new_subset {Tag : Type} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R A B : PacketRequest m n k b} (h : OrdinaryRoomFits C R A)
    (hl : ∀ x ∈ B.labels, x ∉ R.labels → x ∈ A.labels)
    (ht : ∀ t ∈ B.transitions, t ∉ R.transitions → t ∈ A.transitions)
    (hu : ∀ u ∈ B.domainUses, u ∉ R.domainUses → u ∈ A.domainUses)
    (hq : ∀ U ∈ B.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements →
      U ∈ A.ordinaryDomainRequirements) :
    OrdinaryRoomFits C R B := by
  obtain ⟨f1, f2, f3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    refine f1 sign α hα ?_
    rcases hnew with ⟨h1, h2⟩ | ⟨u, hu', hu2, hs, hl'⟩ | ⟨t, ht', ht2, rest⟩
    · exact Or.inl ⟨hl _ h1 h2, h2⟩
    · exact Or.inr (Or.inl ⟨u, hu u hu' hu2, hu2, hs, hl'⟩)
    · exact Or.inr (Or.inr ⟨t, ht t ht' ht2, ht2, rest⟩)
  · intro U hU hnot
    exact f2 U (hq U hU hnot) hnot
  · intro U hU
    apply f3 U
    rcases hU with ⟨t, ht', ht2, hdom⟩ | ⟨x, hx', hx2, hdom⟩ | ⟨u, hu', hu2, hdom⟩
    · exact Or.inl ⟨t, ht t ht' ht2, ht2, hdom⟩
    · exact Or.inr (Or.inl ⟨x, hl x hx' hx2, hx2, hdom⟩)
    · exact Or.inr (Or.inr ⟨u, hu u hu' hu2, hu2, hdom⟩)

/-- The derivative family over a base family `S₀` of request `Q`, on the overlay of the derivative
request `r`. Its histories are those of `S₀` read on `r`; its tests are the base tests weakened
along the overlay, its evaluations the overlay evaluations of the base ones, and its bounds the
base bounds transported by `boundsOfBase`. -/
def derivFamilyOf (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    {rate : ℝ} {r Q : PacketRequest m n k b}
    (S₀ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivRaised D K r)).Refines Q)
    (hjo : Q.retainedJoins = r.retainedJoins)
    (hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation
      (K.evaluationMap.prepare (derivRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))))
    (hgrF : PacketLabelGrowth S₀.family S₀.evaluation (K.evaluationMap.prepare (derivRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))))
    (hside : K.evaluationMap.sideNeed (derivRaised D K r)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))) ≤
      (derivRaised D K r).minimumSideWeight) :
    SelectedHistoryFamily (derivAvailability_def D K reads) rate ((derivRaised D K r).overlay Q) where
  family := S₀.family.weaken
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr)) rfl
  evaluation q := K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)
  bounds := (K.evaluationMap.boundsOfBase ℕ (derivRaised D K r) Q hpr S₀.family S₀.evaluation _
    S₀.bounds hgrF hside).choose
  history q :=
    { request := r
      baseHistory := S₀.history q
      prep_refines := by rw [S₀.request q]; exact hpr
      joins_eq := by rw [S₀.request q]; exact hjo
      growth := hgr q }
  request q := by
    change (derivRaised D K r).overlay (D.availability.state (S₀.history q)).request = _
    rw [S₀.request q]
  tests q := PacketTest.weaken_heq (S₀.request q)
    (congrArg (fun X => (derivRaised D K r).overlay X) (S₀.request q)) (S₀.tests q)
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans
      (show (K.evaluationMap.prepare (derivRaised D K r)).Refines
        (D.availability.state (S₀.history q)).request by rw [S₀.request q]; exact hpr)))
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
  lifts q := (K.evaluationMap.evaluateOverlay_lift _ _).trans
    ((S₀.lifts q).trans (K.evaluationMap.evaluateOverlay_lift hpr _).symm)
  forward := S₀.forward
  clock_split := S₀.clock_split
  controls :=
    { start := S₀.controls.start
      start_bound := fun q =>
        ((S₀.family.test q).weaken_commonStart_of_backstep
          (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr)) rfl).le.trans
          (S₀.controls.start_bound q)
      path_bound := S₀.controls.path_bound
      polylogPower := S₀.controls.polylogPower
      polylog_bound := S₀.controls.polylog_bound
      bufferPower := S₀.controls.bufferPower
      buffer_bound := S₀.controls.buffer_bound
      sideWeight := S₀.controls.sideWeight
      side_weight_bound := S₀.controls.side_weight_bound
      epsilon := S₀.controls.epsilon
      epsilon_positive := S₀.controls.epsilon_positive
      epsilon_fixed := S₀.controls.epsilon_fixed }
  anchors_far := S₀.anchors_far
  rate := fun q i u hu => S₀.rate q i u
    (((S₀.family.test q).commonStart_le_weakenCut
      (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))).trans_lt hu)

/-- The request `R` with the labels, uses, transitions and words of `L`. -/
private def withGrowthShape (R L : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := L.labels
    domainUses := L.domainUses
    transitions := L.transitions
    derivatives := L.derivatives
    derivatives_sublist := L.derivatives_sublist }

private theorem withGrowthShape_same (R L : PacketRequest m n k b) :
    (withGrowthShape R L).SameGrowthShape L :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Copying a smaller item list onto `R` is a growth extension of `R` when those items are `R`'s. -/
private theorem withGrowthShape_growthExtension {R L : PacketRequest m n k b}
    (hl : L.labels ⊆ R.labels) (hu : ∀ u ∈ L.domainUses, u ∈ R.domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ R.transitions) (hd : L.derivatives ⊆ R.derivatives) :
    (withGrowthShape R L).GrowthExtension R := by
  refine ⟨⟨hl, Finset.Subset.refl _, hd, hu, le_rfl, fun _ => le_rfl, ht, Finset.Subset.refl _,
      le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩,
    rfl, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Raising the side weight of a growth extension, when the raised weight still fits. -/
private theorem growthExtension_raise_le {L R : PacketRequest m n k b} (h : L.GrowthExtension R)
    (W : ℝ) (hside : (L.raiseSideWeight W).minimumSideWeight ≤ R.minimumSideWeight) :
    (L.raiseSideWeight W).GrowthExtension R := by
  rcases h with ⟨href, hj, hd, he, hn, hjet, htay, hb, ha, hs, hc⟩
  rcases href with ⟨hl, hjo, hder, hu, -, heps, htr, hno, hjet', ht', hb', hsm, hlg, hreq⟩
  exact ⟨⟨hl, hjo, hder, hu, hside, heps, htr, hno, hjet', ht', hb', hsm, hlg, hreq⟩,
    hj, hd, he, hn, hjet, htay, hb, ha, hs, hc⟩

/-- The raised derivative request keeps every item of its input. -/
private theorem derivRaised_item_superset (D : PacketData C) (K : DerivativeConstruction C S slot)
    (r : PacketRequest m n k b) :
    r.labels ⊆ (derivRaised D K r).labels ∧
      (∀ u ∈ r.domainUses, u ∈ (derivRaised D K r).domainUses) ∧
      (∀ t ∈ r.transitions, t ∈ (derivRaised D K r).transitions) ∧
      r.derivatives ⊆ (derivRaised D K r).derivatives := by
  rcases (derivControlPlan K r).refines with
    ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
  exact ⟨hl, hu, ht, hd⟩

/-- A growth constant `L ↦ gt L (g (prep L))` reads only the shape of `L`. -/
private theorem growthTransport_sameShape {gt : PacketRequest m n k b → ℝ → ℝ}
    {prep : PacketRequest m n k b → PacketRequest m n k b}
    (hinv : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, gt L K = gt L' K) ∧ (prep L).SameGrowthShape (prep L'))
    {g : PacketRequest m n k b → ℝ}
    (hg : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → g L = g L')
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    gt L (g (prep L)) = gt L' (g (prep L')) := by
  obtain ⟨h1, h2⟩ := hinv L L' h
  rw [h1 (g (prep L)), hg (prep L) (prep L') h2]

/-- Label growth of a base family at extensions of `Rb`, read on the derivative overlay of `r`. -/
private theorem derivOverlay_labelGrowth (D : PacketData C) (K : DerivativeConstruction C S slot)
    {r Q Rb : PacketRequest m n k b} {rate : ℝ}
    (S₀ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivRaised D K r)).Refines Q)
    (hGE : (K.evaluationMap.prepare (derivRaised D K r)).GrowthExtension Rb)
    (hGr : S₀.GrowthAt Rb D.uniform_forward_anchors.growthBound)
    {L : PacketRequest m n k b}
    (hl : L.labels ⊆ (derivRaised D K r).labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ (derivRaised D K r).domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ (derivRaised D K r).transitions)
    (hd : L.derivatives ⊆ (derivRaised D K r).derivatives) :
    PacketLabelGrowth
      (S₀.family.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivRaised D K r)).trans hpr)) rfl)
      (fun q => K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q))
      L (derivGrowthBound D K L) := by
  let Rₑ := derivRaised D K r
  let L₀ := withGrowthShape Rₑ L
  have hL₀ : L₀.GrowthExtension Rₑ := withGrowthShape_growthExtension hl hu ht hd
  have hprep : (K.evaluationMap.prepare L₀).GrowthExtension Rb :=
    (K.evaluationMap.prepare_growthExtension _ _ hL₀).trans hGE
  have hbase := (hGr _ hprep).1
  have hgrow := K.evaluationMap.growthOfBase ℕ Rₑ Q hpr S₀.family S₀.evaluation L₀
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L₀)) hL₀ hbase
  have hconst := growthTransport_sameShape K.evaluationMap.growthControlInvariant
    D.uniform_forward_anchors.growthBound_sameShape L₀ L (withGrowthShape_same Rₑ L)
  rw [hconst] at hgrow
  exact PacketLabelGrowth.of_sameShape
    ⟨(withGrowthShape_same Rₑ L).1.symm, (withGrowthShape_same Rₑ L).2.1.symm,
      (withGrowthShape_same Rₑ L).2.2.1.symm, (withGrowthShape_same Rₑ L).2.2.2.symm⟩ hgrow

/-- The same growth on one derivative history state. -/
private theorem derivHistory_state_growth (D : PacketData C) (K : DerivativeConstruction C S slot)
    (h : DerivHistory D K) {Rb : PacketRequest m n k b}
    (hGE : (K.evaluationMap.prepare (derivRaised D K h.request)).GrowthExtension Rb)
    (hGr : ∀ L : PacketRequest m n k b, L.GrowthExtension Rb →
      PacketLabelGrowth (D.availability.state h.baseHistory).family
        (D.availability.state h.baseHistory).evaluation L
        (D.uniform_forward_anchors.growthBound L))
    {L : PacketRequest m n k b}
    (hl : L.labels ⊆ (derivRaised D K h.request).labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ (derivRaised D K h.request).domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ (derivRaised D K h.request).transitions)
    (hd : L.derivatives ⊆ (derivRaised D K h.request).derivatives) :
    PacketLabelGrowth (DerivHistory.state h).family (DerivHistory.state h).evaluation L
      (derivGrowthBound D K L) := by
  let Rₑ := derivRaised D K h.request
  let L₀ := withGrowthShape Rₑ L
  have hL₀ : L₀.GrowthExtension Rₑ := withGrowthShape_growthExtension hl hu ht hd
  have hprep : (K.evaluationMap.prepare L₀).GrowthExtension Rb :=
    (K.evaluationMap.prepare_growthExtension _ _ hL₀).trans hGE
  have hbase := hGr _ hprep
  have hgrow := K.evaluationMap.growthOfBase Unit Rₑ _ h.prep_refines
    (D.availability.state h.baseHistory).family
    (D.availability.state h.baseHistory).evaluation L₀
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L₀)) hL₀ hbase
  have hconst := growthTransport_sameShape K.evaluationMap.growthControlInvariant
    D.uniform_forward_anchors.growthBound_sameShape L₀ L (withGrowthShape_same Rₑ L)
  rw [hconst] at hgrow
  exact PacketLabelGrowth.of_sameShape
    ⟨(withGrowthShape_same Rₑ L).1.symm, (withGrowthShape_same Rₑ L).2.1.symm,
      (withGrowthShape_same Rₑ L).2.2.1.symm, (withGrowthShape_same Rₑ L).2.2.2.symm⟩ hgrow

/-- Items of a growth extension of `R'` sit in the raised derivative request of
`{ R' with ordinary := ρ.ordinary }`. -/
private theorem growthExtension_items_raised (D : PacketData C) (K : DerivativeConstruction C S slot)
    {ρ R' L : PacketRequest m n k b} (hL : L.GrowthExtension R') :
    L.labels ⊆ (derivRaised D K { R' with ordinary := ρ.ordinary }).labels ∧
      (∀ u ∈ L.domainUses,
        u ∈ (derivRaised D K { R' with ordinary := ρ.ordinary }).domainUses) ∧
      (∀ t ∈ L.transitions,
        t ∈ (derivRaised D K { R' with ordinary := ρ.ordinary }).transitions) ∧
      L.derivatives ⊆ (derivRaised D K { R' with ordinary := ρ.ordinary }).derivatives := by
  rcases derivRaised_item_superset D K { R' with ordinary := ρ.ordinary } with ⟨hl, hu, ht, hd⟩
  rcases hL.refines with ⟨hl', -, hd', hu', -, -, ht', -, -, -, -, -, -, -⟩
  exact ⟨hl'.trans hl, fun u h => hu u (hu' u h), fun t h => ht t (ht' t h), hd'.trans hd⟩

/-- Cast a one-point family across an equality of its request. -/
private theorem cast_family_test {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (T : PacketTest F n b R')
    (hR : R = R') (hT : HEq (fam.test ()) T) : (hR ▸ fam).test () = T := by
  subst hR
  exact eq_of_heq hT

private theorem cast_family_samePath {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') :
    SamePacketPath (fam.test ()) ((hR ▸ fam).test ()) := by
  subst hR
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cast_family_anchor {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') :
    (fam.test ()).workingAnchor = ((hR ▸ fam).test ()).workingAnchor := by
  subst hR
  rfl

private theorem cast_family_epsilon {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (j : Fin m) :
    (fam.test ()).geometry.epsilon j = ((hR ▸ fam).test ()).geometry.epsilon j := by
  subst hR
  rfl

private theorem cast_family_start {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) :
    ((fam.test ()).geometry.room sign j).start =
      (((hR ▸ fam).test ()).geometry.room sign j).start := by
  subst hR
  rfl

private theorem cast_family_good {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) (u : ℝ) :
    ((fam.test ()).geometry.room sign j).good u =
      (((hR ▸ fam).test ()).geometry.room sign j).good u := by
  subst hR
  rfl

private theorem cast_family_collar {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) :
    ((fam.test ()).geometry.room sign j).collar =
      (((hR ▸ fam).test ()).geometry.room sign j).collar := by
  subst hR
  rfl

private theorem pathState_eq_heq {Q : PacketCore Tag F n b} {s t : PacketPathState Q}
    (hr : s.request = t.request) (hf : HEq s.family t.family) (he : HEq s.evaluation t.evaluation)
    (hb : HEq s.bounds t.bounds) : s = t := by
  cases s
  cases t
  cases hr
  cases hf
  cases he
  cases hb
  rfl

/-- A path state whose request, family and evaluation match a one-point family is that
family's exact state. The bounds witness is the state's own bounds, read after the
request equality has identified the two family types. -/
private theorem packetPathState_exact_of_heq {Q : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (s : PacketPathState Q)
    (fam : ControlledPacketTests F b R Unit)
    (ev : ∀ u, PacketEvaluation Q (fam.test u))
    (hr : s.request = R) (hf : HEq s.family fam) (he : HEq s.evaluation ev) :
    ∃ bounds : DifferentiatedPacketBounds fam ev,
      s = { request := R, family := fam, evaluation := ev, bounds := bounds } := by
  cases s
  subst hr
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq he
  exact ⟨_, rfl⟩

/-- The weakened base family, read at one member, is the reindexed weakened family.
Substitution of the base state avoids rewriting under `DerivHistory.family`. -/
private theorem derivFamily_heq_of_base (D : PacketData C) (K : DerivativeConstruction C S slot)
    {r Q : PacketRequest m n k b} (s : PacketPathState C)
    (fam : ControlledPacketTests F b Q ℕ) (ev : ∀ i, PacketEvaluation C (fam.test i)) (q : ℕ)
    (B : DifferentiatedPacketBounds (fam.reindex (fun _ => q)) (fun _ => ev q))
    (hs : s = {
      request := Q
      family := fam.reindex (fun _ => q)
      evaluation := fun _ => ev q
      bounds := B })
    (hpr : (K.evaluationMap.prepare (derivRaised D K r)).Refines Q)
    (hprS : (K.evaluationMap.prepare (derivRaised D K r)).Refines s.request) :
    HEq (s.family.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivRaised D K r)).trans hprS)) rfl)
      ((fam.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivRaised D K r)).trans hpr)) rfl).reindex
        (fun (_ : Unit) => q)) := by
  cases hs
  rfl

/-- The overlay evaluation of a base state is the overlay evaluation of its one-point member.
Substitution of the base state avoids rewriting under `DerivHistory.evaluation`. -/
private theorem derivEval_heq_of_base (D : PacketData C) (K : DerivativeConstruction C S slot)
    {r Q : PacketRequest m n k b} (s : PacketPathState C)
    (fam : ControlledPacketTests F b Q ℕ) (ev : ∀ i, PacketEvaluation C (fam.test i)) (q : ℕ)
    (B : DifferentiatedPacketBounds (fam.reindex (fun _ => q)) (fun _ => ev q))
    (hs : s = {
      request := Q
      family := fam.reindex (fun _ => q)
      evaluation := fun _ => ev q
      bounds := B })
    (hpr : (K.evaluationMap.prepare (derivRaised D K r)).Refines Q)
    (hprS : (K.evaluationMap.prepare (derivRaised D K r)).Refines s.request) :
    HEq (fun u => K.evaluationMap.evaluateOverlay hprS (s.evaluation u))
      (fun _ : Unit => K.evaluationMap.evaluateOverlay hpr (ev q)) := by
  cases hs
  rfl

private theorem derivState_anchor (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) :
    (((derivAvailability_def D K reads).state h).family.test ()).workingAnchor =
      ((D.availability.state h.baseHistory).family.test ()).workingAnchor :=
  rfl

private theorem derivState_epsilon (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) (j : Fin m) :
    (((derivAvailability_def D K reads).state h).family.test ()).geometry.epsilon j =
      ((D.availability.state h.baseHistory).family.test ()).geometry.epsilon j :=
  rfl

private theorem derivState_start (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) (sign : Bool) (j : Fin m) :
    ((((derivAvailability_def D K reads).state h).family.test ()).geometry.room sign j).start =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).start :=
  congrArg BandRoom.start (((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl sign j)

private theorem derivState_good (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) (sign : Bool) (j : Fin m) (u : ℝ) :
    ((((derivAvailability_def D K reads).state h).family.test ()).geometry.room sign j).good u =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).good u :=
  rfl

private theorem derivState_ordinary_value (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) :
    (((derivAvailability_def D K reads).state h).family.test ()).ordinary.value =
      ((D.availability.state h.baseHistory).family.test ()).ordinary.value :=
  rfl

private theorem derivState_room_domain (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) (sign : Bool) (j : Fin m) :
    ((((derivAvailability_def D K reads).state h).family.test ()).geometry.room sign j).domain =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).domain :=
  congrArg BandRoom.domain (((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl sign j)

private theorem cast_test_ordinary_value {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') :
    (fam.test ()).ordinary.value = ((hR ▸ fam).test ()).ordinary.value := by
  subst hR
  rfl

private theorem cast_test_room_domain {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) :
    ((fam.test ()).geometry.room sign j).domain =
      (((hR ▸ fam).test ()).geometry.room sign j).domain := by
  subst hR
  rfl

private theorem derivState_collar (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : (derivAvailability_def D K reads).History) (sign : Bool) (j : Fin m) :
    ((((derivAvailability_def D K reads).state h).family.test ()).geometry.room sign j).collar =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).collar :=
  congrArg BandRoom.collar (((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl sign j)

private theorem samePacketPath_symm {R S : PacketRequest m n k b}
    {A : PacketTest F n b R} {B : PacketTest F n b S} (h : SamePacketPath A B) :
    SamePacketPath B A := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm⟩

private theorem samePacketPath_trans {R S T : PacketRequest m n k b}
    {A : PacketTest F n b R} {B : PacketTest F n b S} {C : PacketTest F n b T}
    (hAB : SamePacketPath A B) (hBC : SamePacketPath B C) : SamePacketPath A C := by
  rcases hAB with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases hBC with ⟨b1, b2, b3, b4, b5, b6⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩

/-- Raising the side weight keeps refinement (a copy of the private lemma of DerivHistories.lean). -/
private theorem refines_raise_copy {L R : PacketRequest m n k b} (h : L.Refines R) (W : ℝ) :
    (L.raiseSideWeight W).Refines (R.raiseSideWeight W) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩
  exact ⟨hl, hj, hd, hu, max_le_max hw le_rfl, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩

private theorem representativeAt_value_eq (D : PacketData C) (K : DerivativeConstruction C S slot)
    {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} {lift₁ lift₂ : Tag} {x : ComplexSpace d}
    (hg : g₁ = g₂) (hlift : lift₁ = lift₂)
    (r₁ : RepresentativeAt g₁ lift₁ x) (r₂ : RepresentativeAt g₂ lift₂ x) :
    r₁.value = r₂.value := by
  cases hg
  cases hlift
  exact g₁.overlap r₁.representative r₂.representative
    (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩

/-- A regime of the derivative core is a regime of the packet at the same points.
The restriction puts every derivative real point in the packet's real domain, and the
logarithms and backgrounds are the same lifted functions. -/
private def sourceRegime (D : PacketData C) (K : DerivativeConstruction C S slot)
    (A : PacketRegimeWitness K.core) : PacketRegimeWitness C where
  point := A.point
  admissible q := K.restriction.real_subset (A.admissible q)
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale q i := by
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : K.core.logarithm true K.core.firstBand i = C.logarithm true C.firstBand i := by
      rw [K.restriction.logarithm, hband]
    have hlift : K.core.realLift (A.point q) = C.realLift (A.point q) :=
      congrFun K.restriction.lift (A.point q)
    have heq := representativeAt_value_eq D K hg hlift
      (K.core.realLogarithm (A.point q) (A.admissible q) i)
      (C.realLogarithm (A.point q) (K.restriction.real_subset (A.admissible q)) i)
    rw [A.flag_scale q i, heq]
  flag_background q i := by
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : K.core.background true K.core.firstBand i = C.background true C.firstBand i := by
      rw [K.restriction.background, hband]
    have hlift : K.core.realLift (A.point q) = C.realLift (A.point q) :=
      congrFun K.restriction.lift (A.point q)
    have heq := representativeAt_value_eq D K hg hlift
      (K.core.realBackground (A.point q) (A.admissible q) i)
      (C.realBackground (A.point q) (K.restriction.real_subset (A.admissible q)) i)
    rw [A.flag_background q i, heq]

/-- Targets of the packet, read on the derivative core. The points already lie in the
derivative real domain, and the logarithms and backgrounds are the packet's. -/
private def derivTargets (K : DerivativeConstruction C S slot)
    {R O : PacketRequest m n k b} (hord : R.ordinary = O.ordinary)
    (T : PacketTargets C O) : PacketTargets K.core R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible q := K.room (T.point_admissible q)
  lift := T.lift
  lift_real q := (T.lift_real q).trans (congrFun K.restriction.lift.symm (T.point q))
  central q := by
    simpa only [(T.lift_real q).trans (congrFun K.restriction.lift.symm (T.point q))] using
      K.core.realCentral (T.point q) (K.room (T.point_admissible q))
  logarithm q i :=
    (T.logarithm q i).cast (congrArg (fun L => L true T.firstBand i) K.restriction.logarithm.symm)
  background q i :=
    (T.background q i).cast (congrArg (fun B => B true T.firstBand i) K.restriction.background.symm)
  logarithm_real q i := by
    simpa only [RepresentativeAt.cast_value] using T.logarithm_real q i
  background_real q i := by
    simpa only [RepresentativeAt.cast_value] using T.background_real q i
  ordinary_range q := by
    simpa [hord] using T.ordinary_range q
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale q i := by
    simpa only [RepresentativeAt.cast_value] using T.flag_scale q i
  flag_background q i := by
    simpa only [RepresentativeAt.cast_value] using T.flag_background q i

/-- Ordinary probes of the derivative packet, for every compact neighbourhood of the germ point.
Source: 03-separation.tex:1146–1166,1288–1299; 04-calculus.tex:704–790. -/
private theorem deriv_probes (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    ∀ Kset : Set (ComplexSpace n), IsCompact Kset → Kset ∈ nhds (fun j => (b j : ℂ)) →
      CertifiedRequestProbeGrowthClause (derivAvailability_def D K reads)
        D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)
        (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
          DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K))
        Kset := by
  intro Kset hK hKn A p M R₀ hR₀
  have hbaseJoins : (derivBaseRequest D K R₀).retainedJoins = ∅ := by
    change (K.evaluationMap.prepare (derivSrc K R₀)).retainedJoins = ∅
    have hjoins0 := (derivPrepared_controlsLoose K R₀).retainedJoins
    rw [← derivSrc] at hjoins0
    rw [hjoins0, hR₀]
  obtain ⟨room, hopen, hb, huse⟩ :=
    D.uniform_forward_anchors.forward_families.probes Kset hK hKn (sourceRegime D K A) p M
      (derivBaseRequest D K R₀) hbaseJoins
  refine ⟨room, hopen, hb, ?_⟩
  intro t ht hconstraint
  obtain ⟨R₁b, Rb, S₀, T₀, lead, hGext, hRef, hjoins, hlarge, hsmall, hlead0, hlead,
      hanchors, hord, hinput, hlift, happrox, hsub, hcert, hgrowth, hVOP, hindex⟩ :=
    huse t ht hconstraint
  have hpr : (K.evaluationMap.prepare (derivRaised D K R₀)).Refines Rb := by
    rw [derivRaisedPrep_eq]
    exact hGext.refines.trans hRef
  have hGEp : (K.evaluationMap.prepare (derivRaised D K R₀)).GrowthExtension R₁b := by
    rw [derivRaisedPrep_eq]
    exact hGext
  have hjo : Rb.retainedJoins = R₀.retainedJoins := by
    rw [hjoins, hR₀]
  have hside : K.evaluationMap.sideNeed (derivRaised D K R₀)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R₀))) ≤
      (derivRaised D K R₀).minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivSrc K R₀).raiseSideWeight _) _ ≤
      max (derivSrc K R₀).minimumSideWeight (derivRaise D K R₀)
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hshape : (derivBaseRequest D K R₀).SameGrowthShape
      (K.evaluationMap.prepare (derivSrc K R₀)) := by
    unfold derivBaseRequest
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hconst := D.uniform_forward_anchors.growthBound_sameShape _ _ hshape
  have hgrF : PacketLabelGrowth S₀.family S₀.evaluation
      (K.evaluationMap.prepare (derivRaised D K R₀))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R₀))) := by
    have hg := (hgrowth _ hGext).1
    rw [hconst, ← derivRaisedPrep_eq] at hg
    exact hg
  have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation
      (K.evaluationMap.prepare (derivRaised D K R₀))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R₀))) := by
    intro q
    have hg := (hgrowth _ hGext).2 q
    rw [hconst, ← derivRaisedPrep_eq] at hg
    exact hg
  let S' := derivFamilyOf D K reads S₀ hpr hjo hgr hgrF hside
  let Rout := (derivRaised D K R₀).overlay Rb
  let R₁ : PacketRequest m n k b := { R₀ with ordinary := Rb.ordinary }
  have hRoom : Rb.ordinary.smaller ⊆ R₀.ordinary.smaller ∧
      Rb.ordinary.larger ⊆ R₀.ordinary.larger := by
    have hSrc := (derivSrc_growthExtension K R₀).refines
    have hPrep := K.evaluationMap.refines (derivSrc K R₀)
    have hsmall : Rb.ordinary.smaller ⊆ R₀.ordinary.smaller :=
      hRef.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hPrep.2.2.2.2.2.2.2.2.2.2.2.1.trans hSrc.2.2.2.2.2.2.2.2.2.2.2.1))
    have hlarge : Rb.ordinary.larger ⊆ R₀.ordinary.larger :=
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hPrep.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSrc.2.2.2.2.2.2.2.2.2.2.2.2.1))
    exact ⟨hsmall, hlarge⟩
  have hGE₁ : R₀.GrowthExtension R₁ := by
    refine ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
        fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, hRoom.1, hRoom.2, fun _ h => h⟩,
      rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hitems := derivRaised_item_superset D K R₀
  have hSrc := (derivSrc_growthExtension K R₀).refines
  have hPrep := K.evaluationMap.refines (derivSrc K R₀)
  have hRef₁ : R₁.Refines Rout := by
    have hsideW : R₀.minimumSideWeight ≤ Rb.minimumSideWeight :=
      hSrc.2.2.2.2.1.trans (hPrep.2.2.2.2.1.trans
        ((le_max_left _ (derivRaise D K R₀)).trans
          (hGext.refines.2.2.2.2.1.trans hRef.2.2.2.2.1)))
    have heps : ∀ j, Rb.maximumJoinEpsilon j ≤ R₀.maximumJoinEpsilon j := by
      intro j
      exact (hRef.2.2.2.2.2.1 j).trans ((hGext.refines.2.2.2.2.2.1 j).trans
        ((hPrep.2.2.2.2.2.1 j).trans (hSrc.2.2.2.2.2.1 j)))
    have hjet : R₀.jetOrder ≤ Rb.jetOrder :=
      hSrc.2.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.2.1))
    have htaylor : R₀.taylorOrder ≤ Rb.taylorOrder :=
      hSrc.2.2.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.2.2.1))
    have hback : R₀.backstep ≤ Rb.backstep :=
      hSrc.2.2.2.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.2.2.2.1))
    have hnorm : R₀.normalizations ⊆ Rb.normalizations :=
      hSrc.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.1))
    have hreq : ∀ U ∈ R₀.ordinaryDomainRequirements, U ∈ Rb.ordinaryDomainRequirements := by
      intro U hU
      exact hRef.2.2.2.2.2.2.2.2.2.2.2.2.2 U
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.2.2.2 U
          (hPrep.2.2.2.2.2.2.2.2.2.2.2.2.2 U
            (hSrc.2.2.2.2.2.2.2.2.2.2.2.2.2 U hU)))
    exact ⟨hitems.1, fun j hj => by simpa [R₁, Rout, hR₀, hjoins] using hj, hitems.2.2.2,
      hitems.2.1, hsideW, heps, hitems.2.2.1, hnorm, hjet, htaylor, hback, subset_rfl, subset_rfl,
      hreq⟩
  let T' := derivTargets K (show Rout.ordinary = Rb.ordinary from rfl) T₀
  have hImg : S₀.ImageAlong DerivHistory.baseHistory S' :=
    ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
  refine ⟨R₁, Rout, S', T', lead, hGE₁, hRef₁, ?_, ?_, ?_, hlead0, hlead, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
  · simpa [Rout, PacketRequest.overlay] using hjoins
  · simpa [Rout, PacketRequest.overlay] using hlarge
  · simpa [Rout, PacketRequest.overlay] using hsmall
  · intro q
    calc (S'.family.test q).path.anchor = (S₀.family.test q).path.anchor := rfl
      _ = (S₀.family.test q).workingAnchor := hanchors q
      _ = (S'.family.test q).workingAnchor := rfl
  · intro q j
    simpa [T', derivTargets] using hord q j
  · intro q
    have hIn := PacketTest.weaken_input (S₀.family.test q)
      (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivRaised D K R₀)).trans hpr))
    calc (S'.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ)
        = (S₀.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) :=
          congrFun hIn _
      _ = (S₀.family.test q).input (((S₀.family.test q).workingAnchor + lead q : ℝ) : ℂ) := by rfl
      _ = fun j => (T₀.point q j : ℂ) := hinput q
      _ = fun j => (T'.point q j : ℂ) := rfl
  · intro q
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    calc (S'.evaluation q).lift true K.core.firstBand
        = (K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)).lift true K.core.firstBand := rfl
      _ = (S₀.evaluation q).lift true K.core.firstBand := by
          rw [K.evaluationMap.evaluateOverlay_lift hpr (S₀.evaluation q)]
      _ = (S₀.evaluation q).lift true C.firstBand := by rw [hband]
      _ = T₀.lift q := hlift q
      _ = T'.lift q := rfl
  · intro r ε hr hε
    exact happrox r ε hr hε
  · intro q z
    exact hsub q z
  · exact ⟨⟨Rb, S₀, hImg, hcert⟩, fun L hL => by
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth hl hu ht hd⟩
  · intro L hL
    have hitemsL : L.labels ⊆ (derivRaised D K R₀).labels ∧
        (∀ u ∈ L.domainUses, u ∈ (derivRaised D K R₀).domainUses) ∧
        (∀ t ∈ L.transitions, t ∈ (derivRaised D K R₀).transitions) ∧
        L.derivatives ⊆ (derivRaised D K R₀).derivatives := by
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact ⟨hl.trans hitems.1, fun u huU => hitems.2.1 u (hu u huU),
        fun tr htr => hitems.2.2.1 tr (ht tr htr), hd.trans hitems.2.2.2⟩
    rcases hitemsL with ⟨hl, hu, htr, hd⟩
    refine ⟨derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth hl hu htr hd, ?_⟩
    intro q
    exact derivHistory_state_growth D K (S'.history q) hGEp
      (fun L' hL' => (hgrowth L' hL').2 q) hl hu htr hd
  · have hOv := (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
    have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
        (S'.family.test q).geometry.room sign j = (S₀.family.test q).geometry.room sign j :=
      (S₀.family.test q).weaken_room_of_backstep hOv rfl sign j
    have starts (q : ℕ) : (S'.family.test q).geometry.commonStart =
        (S₀.family.test q).geometry.commonStart :=
      (S₀.family.test q).weaken_commonStart_of_backstep hOv rfl
    unfold SelectedHistoryFamily.ValueOffsetProfile
    simp only [rooms, starts]
    exact hVOP
  · rcases hindex with ⟨index, hmono, hfree⟩
    exact ⟨index, hmono, fun q => hfree q⟩

/-- Aimed slow families of the derivative packet, with the label growth of the requests they are
selected for. Source: 03-separation.tex:1148–1166,1335–1374; 04-calculus.tex:704–790. -/
private theorem deriv_aimed (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    CertifiedAimedGrowthClause (derivAvailability_def D K reads)
      D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)
      (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
        DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)) := by
  intro p M R T hT
  let base := derivBaseRequest D K R
  let Q := (D.plan base).working
  have hsmallPlan : ((derivPlan D K R).working).ordinary.smaller ⊆ Q.ordinary.smaller := by
    unfold derivPlan overlayBasePlan
    rfl
  let Told := PacketTargets.ofRestrictionSmaller K.restriction hsmallPlan T
  have hTold : ∀ q, OrdinaryConstraint b M (fun j => (Told.point q (Fin.castAdd k j) : ℂ)) := by
    intro q
    simpa [Told, PacketTargets.ofRestrictionSmaller] using hT q
  obtain ⟨σ, lead, S₀, hσ, hlead0, hlead, hanchors, hinput, hlift, hslow, hsub, hcert, hgrowth,
      hVOP⟩ := D.uniform_forward_anchors.forward_families.aimed p M base Told hTold
  have hpr : (K.evaluationMap.prepare (derivRaised D K R)).Refines Q := by
    rw [derivRaisedPrep_eq]
    exact (D.plan base).refines
  have hjo : Q.retainedJoins = R.retainedJoins := by
    rw [D.availability.initial_joins]
    change (K.evaluationMap.prepare (derivSrc K R)).retainedJoins = R.retainedJoins
    have hjoins0 := (derivPrepared_controlsLoose K R).retainedJoins
    rw [← derivSrc] at hjoins0
    exact hjoins0
  have hside : K.evaluationMap.sideNeed (derivRaised D K R)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R))) ≤
      (derivRaised D K R).minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivSrc K R).raiseSideWeight _) _ ≤
      max (derivSrc K R).minimumSideWeight (derivRaise D K R)
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hshape : base.SameGrowthShape (K.evaluationMap.prepare (derivSrc K R)) := by
    unfold derivBaseRequest at base
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hshapeR : (K.evaluationMap.prepare (derivRaised D K R)).SameGrowthShape
      (K.evaluationMap.prepare (derivSrc K R)) := by
    rw [derivRaisedPrep_eq]
    exact hshape
  have hconst := D.uniform_forward_anchors.growthBound_sameShape _ _ hshapeR
  have hGEp : (K.evaluationMap.prepare (derivRaised D K R)).GrowthExtension base := by
    rw [derivRaisedPrep_eq]
    exact PacketRequest.GrowthExtension.refl _
  have hgrF : PacketLabelGrowth S₀.family S₀.evaluation
      (K.evaluationMap.prepare (derivRaised D K R))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R))) := by
    rw [← hconst]
    exact (hgrowth _ hGEp).1
  have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation
      (K.evaluationMap.prepare (derivRaised D K R))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R))) := by
    intro q
    rw [← hconst]
    exact (hgrowth _ hGEp).2 q
  let S' := derivFamilyOf D K reads S₀ hpr hjo hgr hgrF hside
  have hitems := derivRaised_item_superset D K R
  have hImg : S₀.ImageAlong DerivHistory.baseHistory S' :=
    ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
  refine ⟨σ, lead, S', hσ, hlead0, hlead, ?_, ?_, ?_, hslow, hsub, ?_, ?_, ?_⟩
  · intro q
    calc (S'.family.test q).path.anchor = (S₀.family.test q).path.anchor := rfl
      _ = (S₀.family.test q).workingAnchor := hanchors q
      _ = (S'.family.test q).workingAnchor := rfl
  · intro q
    have hIn := PacketTest.weaken_input (S₀.family.test q)
      (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivRaised D K R)).trans hpr))
    calc (S'.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ)
        = (S₀.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) :=
          congrFun hIn _
      _ = (S₀.family.test q).input (((S₀.family.test q).workingAnchor + lead q : ℝ) : ℂ) := rfl
      _ = fun j => (Told.point (σ q) j : ℂ) := hinput q
      _ = fun j => (T.point (σ q) j : ℂ) := by simp [Told, PacketTargets.ofRestrictionSmaller]
  · intro q
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    calc (S'.evaluation q).lift true K.core.firstBand
        = (K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)).lift true K.core.firstBand := rfl
      _ = (S₀.evaluation q).lift true K.core.firstBand := by
          rw [K.evaluationMap.evaluateOverlay_lift hpr (S₀.evaluation q)]
      _ = (S₀.evaluation q).lift true C.firstBand := by rw [hband]
      _ = Told.lift (σ q) := hlift q
      _ = T.lift (σ q) := by simp [Told, PacketTargets.ofRestrictionSmaller]
  · exact ⟨⟨Q, S₀, hImg, hcert⟩, fun L hL => by
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth hl hu ht hd⟩
  · intro L hL
    rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
    exact ⟨derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth
        (hl.trans hitems.1) (fun u huU => hitems.2.1 u (hu u huU))
        (fun tr htr => hitems.2.2.1 tr (ht tr htr)) (hd.trans hitems.2.2.2),
      fun q => derivHistory_state_growth D K (S'.history q) hGEp
        (fun L' hL' => (hgrowth L' hL').2 q)
        (hl.trans hitems.1) (fun u huU => hitems.2.1 u (hu u huU))
        (fun tr htr => hitems.2.2.1 tr (ht tr htr)) (hd.trans hitems.2.2.2)⟩

  · have hOv := (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
    have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
        (S'.family.test q).geometry.room sign j = (S₀.family.test q).geometry.room sign j :=
      (S₀.family.test q).weaken_room_of_backstep hOv rfl sign j
    have starts (q : ℕ) : (S'.family.test q).geometry.commonStart =
        (S₀.family.test q).geometry.commonStart :=
      (S₀.family.test q).weaken_commonStart_of_backstep hOv rfl
    unfold SelectedHistoryFamily.SlowValueOffsetProfile
    simp only [rooms, starts]
    exact hVOP

/-- The certified rebase clause with the angular rooms of the rebased family inside those of the family when `track`
holds (the text of `RebaseWithRoomInclusions`, `FramePolynomial/Pending/CutPayloadRebase.lean`).
Source: `03-separation.tex:91–112,1211–1299`. -/
def RebaseRoomsClause {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growth : PacketRequest m n k b → ℝ)
    (certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop)
    (track : Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R),
    certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits C (R.withRoom R'.ordinary) R' →
    BackgroundRoomFits C (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ certified R'' S' ∧ S'.GrowthAt R' growth ∧
        (track → ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain)

/-- The base request prepared for a later derivative request extends the base
request of the family, and its ordinary fit follows from the output fit. The
source plan of the later request refines that of the history.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–127,245–313. -/
theorem derivLater_prepared (D : PacketData C) (K : DerivativeConstruction C S slot)
    {ρ R₀ R R' : PacketRequest m n k b} (hReq : R = (derivRaised D K ρ).overlay R₀)
    (hpr0 : (K.evaluationMap.prepare (derivRaised D K ρ)).Refines R₀)
    (hjoRho : R₀.retainedJoins = ρ.retainedJoins) (hLater : LaterRequestExtension R R')
    (hFit : OrdinaryRoomFits K.core (R.withRoom R'.ordinary) R') :
    let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
    let Rb : PacketRequest m n k b := (derivNextRequest D K R₀ r'').withRoom R'.ordinary
    LaterRequestExtension R₀ Rb ∧
      (R'.ordinary.smaller ⊆ R₀.ordinary.smaller ∧ R'.ordinary.larger ⊆ R₀.ordinary.larger) ∧
      (derivSrc K ρ).Refines (derivSrc K r'') ∧
      OrdinaryRoomFits C (R₀.withRoom R'.ordinary) Rb := by
  intro r'' Rb
  have hLaterB : LaterRequestExtension R₀ Rb := by
    have hL := hLater
    rw [hReq] at hL
    obtain ⟨⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩, hEps, hAng, hSafe,
      hCollar, hNorm, old⟩ := hL
    have hP := derivPrepared_controlsLoose K r''
    refine ⟨⟨Finset.subset_union_left, ?_, Finset.subset_union_left,
      fun u hu' => List.mem_append_left _ hu', ?_, ?_,
      fun t ht' => List.mem_append_left _ ht', ?_, ?_, ?_, ?_, hs, hg,
      fun U hU => List.mem_append_left _ hU⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ (K.evaluationMap.prepare (derivControlPlan K r'').working).retainedJoins
      rw [hP.retainedJoins]
      exact hj hx
    · exact hw.trans (le_max_of_le_left (le_of_eq hP.minimumSideWeight.symm))
    · intro j
      exact (congrFun hP.maximumJoinEpsilon j).le.trans (he j)
    · exact hn.trans (le_of_eq (congrArg id hP.normalizations.symm))
    · exact hjet.trans hP.jetOrder
    · exact hT.trans hP.taylorOrder
    · exact hb.trans (le_of_eq hP.backstep.symm)
    · intro j hjR
      exact (hEps j hjR).trans (congrFun hP.maximumJoinEpsilon j).ge
    · intro p hp
      change p ∈ (K.evaluationMap.prepare (derivControlPlan K r'').working).angularBufferPowers
      rw [hP.angularBufferPowers]
      exact hAng p hp
    · exact (le_of_eq hP.safeIntervalLength).trans hSafe
    · exact hCollar.trans (le_of_eq hP.collarWindowConstant.symm)
    · intro r hr hnot j hj' l hlj
      change r ∈ (K.evaluationMap.prepare (derivControlPlan K r'').working).normalizations at hr
      rw [hP.normalizations] at hr
      exact hNorm r hr hnot j hj' l hlj
    · intro t ht hj
      rcases List.mem_append.mp ht with kept | fresh
      · exact kept
      obtain ⟨u, hu, eq, use⟩ := K.evaluationMap.prepare_transitions
        (derivSrc K r'') (derivRaised D K ρ) t fresh
      exact hpr0.2.2.2.2.2.2.1 t (use (old u hu (eq.symm ▸ hj)))
  have hRoom : R.ordinary = R₀.ordinary := by rw [hReq]; rfl
  have hRoomSub : R'.ordinary.smaller ⊆ R₀.ordinary.smaller ∧
      R'.ordinary.larger ⊆ R₀.ordinary.larger := by
    have hL := hLater
    rw [hReq] at hL
    rcases hL.1 with ⟨-, -, -, -, -, -, -, -, -, -, -, hs, hg, -⟩
    exact ⟨hs, hg⟩
  have hpr0b : (derivBaseRequest D K ρ).Refines R₀ := by
    rw [← derivRaisedPrep_eq]
    exact hpr0
  -- the source plan of `ρ` refines that of `r''`, and the derivative request `ρ` refines `r''`
  -- the source plan of `ρ` refines the source plan of `r''`
  have hSrcRef : (derivSrc K ρ).Refines (derivSrc K r'') := by
    have hLR := hLater
    rw [hReq] at hLR
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := hLR.1
    have hPρ := derivPrepared_controlsLoose K ρ
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ :=
      K.evaluationMap.refines (derivControlPlan K ρ).working
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivControlPlan K r'').refines
    refine ⟨fun x hx => h1 (l1 hx), ?_, fun x hx => h3 (l3 hx), fun u hu => h4 u (l4 u hu), ?_, ?_,
      fun t ht => h7 t (l7 t ht), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact l2 (by
        show j ∈ R₀.retainedJoins
        rw [hjoRho]
        exact hj)
    · exact hPρ.minimumSideWeight.symm.le.trans (((le_max_left _ _).trans p5).trans (l5.trans h5))
    · intro j
      exact (l6 j).trans ((p6 j).trans (congrFun hPρ.maximumJoinEpsilon j).le)
    · intro x hx
      have hx1 : x ∈ (K.evaluationMap.prepare (derivControlPlan K ρ).working).normalizations := by
        rw [hPρ.normalizations]
        exact hx
      exact h8 (l8 (p8 hx1))
    · exact hPρ.jetOrder.trans (p9.trans (l9.trans h9))
    · exact hPρ.taylorOrder.trans (p10.trans (l10.trans h10))
    · exact (le_of_eq hPρ.backstep.symm).trans (p11.trans (l11.trans h11))
    · exact fun x hx => hx
    · exact fun x hx => hx
    · intro U hU
      exact h14 U (l14 U (p14 U (q14 U hU)))
  have hR0R' : R₀.minimumSideWeight ≤ R'.minimumSideWeight := by
    have hL := hLater
    rw [hReq] at hL
    exact hL.1.2.2.2.2.1
  have hsrMsw : R₀.minimumSideWeight ≤ (derivSrc K r'').minimumSideWeight :=
    hR0R'.trans (derivControlPlan K r'').refines.2.2.2.2.1
  have hdρ : derivRaise D K ρ ≤ R₀.minimumSideWeight := by
    have h := (K.evaluationMap.refines (derivRaised D K ρ)).2.2.2.2.1.trans hpr0.2.2.2.2.1
    exact (le_max_right _ _).trans h
  have hRhoRho : (derivRaised D K ρ).Refines (derivRaised D K r'') := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hSrcRef
    refine ⟨s1, s2, s3, s4, ?_, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩
    exact max_le (s5.trans (le_max_left _ _)) (hdρ.trans (hsrMsw.trans (le_max_left _ _)))
  have hprRoom : (K.evaluationMap.prepare (derivRaised D K ρ)).Refines
      (R₀.withRoom R'.ordinary) := by
    rcases hpr0 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
      hRoomSub.1.trans a12, hRoomSub.2.trans a13, a14⟩
  have hFitRaised : OrdinaryRoomFits K.core (R.withRoom R'.ordinary) (derivRaised D K r'') := by
    obtain ⟨X, ht, hl, hu⟩ := K.itemLists
    have hcl := sourceClosed_local ρ (R.withRoom R'.ordinary) (by rw [hReq]; rfl)
      (by rw [hReq]; rfl) (by rw [hReq]; rfl)
    exact sourcePlan_outputRoomFits C K.core X K.restriction.backgroundAtlas ht hl hu
      (R.withRoom R'.ordinary) R' (derivRaised D K r'') hcl.1 hcl.2 hFit rfl rfl rfl
      (fun U hU hnot => hFit.2.1 U hU hnot)
  have hFitBout : OrdinaryRoomFits C (R₀.withRoom R'.ordinary)
      (K.evaluationMap.prepare (derivRaised D K r'')) :=
    K.roomFit.prepare_roomFits (derivRaised D K ρ) (derivRaised D K r'')
      (R₀.withRoom R'.ordinary) hRhoRho
      (by
        have hOv : (derivRaised D K ρ).overlay (R₀.withRoom R'.ordinary) =
            (((derivRaised D K ρ).overlay R₀).withRoom R'.ordinary) := rfl
        rw [hOv, ← hReq]
        exact hFitRaised) hprRoom
  have hFitB : OrdinaryRoomFits C (R₀.withRoom R'.ordinary) Rb := by
    rw [derivRaisedPrep_eq] at hFitBout
    refine fits_of_new_subset hFitBout ?_ ?_ ?_ ?_
    · intro x hx hnot
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hnot
      · exact h
    · intro t ht hnot
      rcases List.mem_append.mp ht with h | h
      · exact absurd h hnot
      · exact h
    · intro u hu hnot
      rcases List.mem_append.mp hu with h | h
      · exact absurd h hnot
      · exact h
    · intro U hU hnot
      rcases List.mem_append.mp hU with h | h
      · exact absurd h hnot
      · exact h
  exact ⟨hLaterB, hRoomSub, hSrcRef, hFitB⟩

/-- The base request prepared for a later derivative request keeps the held
demands of the base request of the family.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313,356–402. -/
theorem derivLater_held (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) {rate : ℝ} {R R₀ R' : PacketRequest m n k b}
    (T : SelectedHistoryFamily (derivAvailability_def D K reads) rate R)
    (T₀ : SelectedHistoryFamily D.availability rate R₀)
    (image : T₀.ImageAlong DerivHistory.baseHistory T) (held : HeldDemandsKept R R') :
    HeldDemandsKept R₀ ((derivNextRequest D K R₀
      { R' with ordinary := (T.history 0).request.ordinary }).withRoom R'.ordinary) := by
  let later : PacketRequest m n k b := { R' with ordinary := (T.history 0).request.ordinary }
  have working : (T.history 0).workingRequest = R := T.request 0
  have kept : HeldDemandsKept (T.history 0).workingRequest later := by
    rw [working]
    exact ⟨held.words, ⟨held.items.labels, held.items.uses, held.items.normalizations,
      held.items.transitions, held.items.earlierTransitions⟩, held.entries⟩
  have base : (D.availability.state (T.history 0).baseHistory).request = R₀ := by
    rw [image.1 0, T₀.request 0]
  have next : HeldDemandsKept (D.availability.state (T.history 0).baseHistory).request
      (derivNextRequest D K (D.availability.state (T.history 0).baseHistory).request later) :=
    derivNextPreparedDemands reads (T.history 0) later kept
  rw [base] at next
  exact ⟨next.words, ⟨next.items.labels, next.items.uses, next.items.normalizations,
    next.items.transitions, next.items.earlierTransitions⟩, next.entries⟩

/-- Same-path rebase of the derivative packet to a room that contains the family's values, with nested rooms
when the packet's rebase has them.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
private theorem deriv_rebaseWith (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) (track : Prop)
    (hD : RebaseRoomsClause D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified track) :
    RebaseRoomsClause (derivAvailability_def D K reads)
      D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)
      (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
        DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)) track := by

  intro R S hS R' hLater hHeld hVal hFit _
  rcases hS with ⟨⟨R₀, S₀, hImage, hCert⟩, _hGrowthS⟩
  -- the derivative request of the first history and the derivative later request `r''`
  let ρ : PacketRequest m n k b := (S.history 0).request
  -- the derivative request is the overlay of its first history's derivative request on the base
  have hReq : R = (derivRaised D K ρ).overlay R₀ := by
    have h0 := S.request 0
    have h1 := hImage.1 0
    have h2 := S₀.request 0
    change ((derivRaised D K ρ).overlay
      (D.availability.state (DerivHistory.baseHistory (S.history 0))).request) = R at h0
    rw [h1, h2] at h0
    exact h0.symm
  let r'' : PacketRequest m n k b := { R' with ordinary := ρ.ordinary }
  -- the base later request: the join of the base request with the prepared raised `r''`,
  -- on the base room
  let Rb : PacketRequest m n k b := (derivNextRequest D K R₀ r'').withRoom R'.ordinary
  have hpr0 : (K.evaluationMap.prepare (derivRaised D K ρ)).Refines R₀ := by
    have h := (S.history 0).prep_refines
    rw [hImage.1 0, S₀.request 0] at h
    exact h
  have hjoRho : R₀.retainedJoins = ρ.retainedJoins := by
    have h := (S.history 0).joins_eq
    rw [hImage.1 0, S₀.request 0] at h
    exact h
  have hpr0b : (derivBaseRequest D K ρ).Refines R₀ := by
    rw [← derivRaisedPrep_eq]
    exact hpr0
  obtain ⟨hLaterB, hRoomSub, hSrcRef, hFitB⟩ := derivLater_prepared D K hReq hpr0 hjoRho hLater hFit
  have hHeldB : HeldDemandsKept R₀ Rb := derivLater_held D K reads S S₀ hImage hHeld
  have hBackgroundB : BackgroundRoomFits C (R₀.withRoom Rb.ordinary) Rb :=
    D.uniform_forward_anchors.certified_background_later R₀ S₀ hCert Rb hLaterB hHeldB hFitB
  have hValB : ∀ q sign (j : Fin m) z,
      z ∈ ((S₀.family.test q).geometry.room sign j).domain →
        (S₀.family.test q).ordinary.value z ∈ Rb.ordinary.larger := by
    intro q sign j z hz
    have hbaseHist : (S.history q).baseHistory = S₀.history q := hImage.1 q
    have hRbase : (D.availability.state (S.history q).baseHistory).request = R₀ := by
      rw [hbaseHist]; exact S₀.request q
    have hTbase : HEq ((D.availability.state (S.history q).baseHistory).family.test ())
        (S₀.family.test q) := by rw [hbaseHist]; exact S₀.tests q
    have hcastBase := cast_family_test
      ((D.availability.state (S.history q).baseHistory).family) (S₀.family.test q) hRbase hTbase
    have hRS : ((derivAvailability_def D K reads).state (S.history q)).request = R := S.request q
    have hTS : HEq (((derivAvailability_def D K reads).state (S.history q)).family.test ())
        (S.family.test q) := S.tests q
    have hcastS := cast_family_test
      (((derivAvailability_def D K reads).state (S.history q)).family) (S.family.test q) hRS hTS
    have hzS : z ∈ ((S.family.test q).geometry.room sign j).domain := by
      rw [← hcastS, ← cast_test_room_domain _ hRS sign j,
        derivState_room_domain D K reads (S.history q) sign j,
        cast_test_room_domain _ hRbase sign j, hcastBase]
      exact hz
    have hvalS : (S₀.family.test q).ordinary.value z =
        (S.family.test q).ordinary.value z := by
      rw [← hcastBase, ← cast_test_ordinary_value _ hRbase,
        ← derivState_ordinary_value D K reads (S.history q),
        cast_test_ordinary_value _ hRS, hcastS]
    rw [hvalS]
    exact hVal q sign j z hzS
  obtain ⟨R₂, hRef₂, hLater₂, hFit₂, hJoins₂, hCollar₂, minShift, hmin, hback₂, hFam₂⟩ :=
    hD R₀ S₀ hCert Rb hLaterB hHeldB hValB hFitB hBackgroundB
  have hRbJoins : Rb.retainedJoins = r''.retainedJoins :=
    (derivPrepared_controlsLoose K r'').retainedJoins
  have hjo : R₂.retainedJoins = r''.retainedJoins := hJoins₂.trans hRbJoins
  have hside : K.evaluationMap.sideNeed (derivRaised D K r'')
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r''))) ≤
      (derivRaised D K r'').minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivSrc K r'').raiseSideWeight _) _ ≤
      max (derivSrc K r'').minimumSideWeight _
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  -- the growth of the base states at the prepared raised request
  have hRefOut : R'.Refines ((derivRaised D K r'').overlay R₂) := by
    have hP := derivPrepared_controlsLoose K r''
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hRef₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivControlPlan K r'').refines
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivControlPlan K r'').working
    have hRoom : R.ordinary = R₀.ordinary := by rw [hReq]; rfl
    refine ⟨h1, ?_, h3, h4, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show R'.retainedJoins ⊆ R₂.retainedJoins
      rw [hJoins₂, hRbJoins]
    · exact ((h5.trans g5).trans (le_max_left _ _)).trans a5
    · intro j
      exact (a6 j).trans (congrFun hP.maximumJoinEpsilon j).le
    · intro x hx
      exact a8 (by
        show x ∈ (K.evaluationMap.prepare (derivControlPlan K r'').working).normalizations
        rw [hP.normalizations]
        exact hx)
    · exact hP.jetOrder.trans a9
    · exact hP.taylorOrder.trans a10
    · exact (le_of_eq hP.backstep.symm).trans a11
    · show R₂.ordinary.smaller ⊆ R'.ordinary.smaller
      exact a12
    · show R₂.ordinary.larger ⊆ R'.ordinary.larger
      exact a13
    · intro U hU
      exact a14 U (List.mem_append_right _ (g14 U (h14 U hU)))
  have hLaterOut : LaterRequestExtension R ((derivRaised D K r'').overlay R₂) := by
    have hLR := hLater
    rw [hReq] at hLR ⊢
    obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, le2, le3, le4, le5,
      le6, old⟩ := hLR
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩, oe2, oe3, oe4, oe5,
      oe6, _⟩ := hLater₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      (derivControlPlan K r'').refines
    exact ⟨⟨fun x hx => h1 (l1 hx), o2, fun x hx => h3 (l3 hx), fun u hu => h4 u (l4 u hu), o5, o6,
      fun t ht => h7 t (l7 t ht), o8, o9, o10, o11, o12, o13, o14⟩, oe2, oe3, oe4, oe5, oe6, old⟩
  have hFitOut : OrdinaryRoomFits K.core (R.withRoom R'.ordinary)
      ((derivRaised D K r'').overlay R₂) := by
    obtain ⟨X, ht, hl, hu⟩ := K.itemLists
    have hcl := sourceClosed_local ρ (R.withRoom R'.ordinary) (by rw [hReq]; rfl)
      (by rw [hReq]; rfl) (by rw [hReq]; rfl)
    refine sourcePlan_outputRoomFits C K.core X K.restriction.backgroundAtlas ht hl hu
      (R.withRoom R'.ordinary) R' ((derivRaised D K r'').overlay R₂) hcl.1 hcl.2 hFit rfl rfl rfl ?_
    intro U hU hnot
    have hnot0 : U ∉ R₀.ordinaryDomainRequirements := by
      rw [hReq] at hnot
      change U ∉ R₀.ordinaryDomainRequirements
      exact hnot
    have hclos := hFit₂.2.1 U hU hnot0
    change closure R'.ordinary.larger ⊆ U
    exact hclos
  have hRhoQ : ((derivSrc K ρ).raiseSideWeight (derivRaise D K r'')).Refines
      (derivRaised D K r'') :=
    refines_raise_copy hSrcRef (derivRaise D K r'')
  -- the room of `r''` contains the base room of `R₀`, through the preparation of `ρ`
  have hV : R₀.ordinary.larger ⊆ (derivRaised D K r'').ordinary.larger := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hpr0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivRaised D K ρ)
    exact e13.trans g13
  have hW : R₀.ordinary.smaller ⊆ (derivRaised D K r'').ordinary.smaller := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hpr0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
      K.evaluationMap.refines (derivRaised D K ρ)
    exact e12.trans g12
  have hWV : R₀.ordinary.smaller ⊆ R₀.ordinary.larger :=
    subset_closure.trans R₀.ordinary.closure_inside
  have hNew : ∀ U, PacketRequest.NewItemDomain K.core
      ((derivSrc K ρ).raiseSideWeight (derivRaise D K r'')) (derivRaised D K r'') U →
      closure R'.ordinary.larger ⊆ U := by
    intro U hU
    have hR'' : PacketRequest.NewItemDomain K.core (R.withRoom R'.ordinary)
        ((derivRaised D K r'').overlay R₂) U := by
      rw [hReq]
      exact hU
    exact hFitOut.2.2 U hR''
  have hprep := K.prepare_room ((derivSrc K ρ).raiseSideWeight (derivRaise D K r''))
    (derivRaised D K r'') hRhoQ R'.ordinary.larger R'.ordinary.smaller
    (hRoomSub.2.trans hV) (hRoomSub.1.trans hW)
    (subset_closure.trans R'.ordinary.closure_inside) hNew
  have hLarge : R₀.ordinary.larger ⊆
      (K.evaluationMap.prepare ((derivSrc K ρ).raiseSideWeight (derivRaise D K r''))).ordinary.larger := by
    rw [K.evaluationMap.prepare_raiseSideWeight]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    exact p13
  have hSmall : R₀.ordinary.smaller ⊆
      (K.evaluationMap.prepare ((derivSrc K ρ).raiseSideWeight (derivRaise D K r''))).ordinary.smaller := by
    rw [K.evaluationMap.prepare_raiseSideWeight]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hpr0b
    exact p12
  have hLarge2 : R'.ordinary.larger ⊆
      (K.evaluationMap.prepare (derivRaised D K r'')).ordinary.larger := fun x hx =>
    hprep.1 ⟨hLarge (hRoomSub.2 hx), hx⟩
  have hSmall2 : R'.ordinary.smaller ⊆
      (K.evaluationMap.prepare (derivRaised D K r'')).ordinary.smaller := fun x hx =>
    hprep.2 ⟨hSmall (hRoomSub.1 hx), hx⟩
  have hprRb : (K.evaluationMap.prepare (derivRaised D K r'')).Refines Rb := by
    rw [derivRaisedPrep_eq] at hLarge2 hSmall2 ⊢
    exact ⟨fun x hx => Finset.mem_union_right _ hx, fun x hx => hx, Finset.subset_union_right,
      fun u hu => List.mem_append_right _ hu, le_rfl, fun j => le_rfl,
      fun t ht => List.mem_append_right _ ht, Finset.Subset.refl _, le_rfl, le_rfl, le_rfl,
      hSmall2, hLarge2, fun U hU => List.mem_append_right _ hU⟩
  have hpr : (K.evaluationMap.prepare (derivRaised D K r'')).Refines R₂ := hprRb.trans hRef₂
  have hGE : (K.evaluationMap.prepare (derivSrc K r'')).GrowthExtension Rb := by
    rw [derivRaisedPrep_eq] at hLarge2 hSmall2
    exact ⟨⟨fun x hx => Finset.mem_union_right _ hx, fun x hx => hx, Finset.subset_union_right,
      fun u hu => List.mem_append_right _ hu, le_max_left _ _, fun j => le_rfl,
      fun t ht => List.mem_append_right _ ht, Finset.Subset.refl _, le_rfl, le_rfl, le_rfl,
      hSmall2, hLarge2, fun U hU => List.mem_append_right _ hU⟩,
      rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hGEprep : (K.evaluationMap.prepare (derivRaised D K r'')).GrowthExtension Rb := by
    have hprb := hprRb
    rw [derivRaisedPrep_eq] at hprb ⊢
    exact growthExtension_raise_le hGE _ hprb.2.2.2.2.1
  refine ⟨(derivRaised D K r'').overlay R₂, hRefOut, hLaterOut, hFitOut, ?_, ?_, minShift, hmin,
    ?_, ?_⟩
  · exact hJoins₂.trans hRbJoins
  · exact ((derivPrepared_controlsLoose K r'').collarWindowConstant).symm.le.trans
      (le_trans le_rfl hCollar₂)
  · rw [hReq]
    exact hback₂
  · intro shift hshift
    obtain ⟨S₂, hExact₂, hFloor₂, hSucc₂, hExpr₂, hClock₂, hPhase₂, hCert₂, hGrowth₂, hRooms₂⟩ :=
      hFam₂ shift hshift
    have hgrF : PacketLabelGrowth S₂.family S₂.evaluation
        (K.evaluationMap.prepare (derivRaised D K r''))
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r''))) := by
      rw [derivRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight (hGrowth₂ _ hGE).1
    have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₂.history q)).family
        (D.availability.state (S₂.history q)).evaluation
        (K.evaluationMap.prepare (derivRaised D K r''))
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r''))) := by
      intro q
      rw [derivRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight ((hGrowth₂ _ hGE).2 q)
    let S' := derivFamilyOf D K reads S₂ hpr hjo hgr hgrF hside
    have hImg : S₂.ImageAlong DerivHistory.baseHistory S' :=
      ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
    have hitemsR'' : ∀ {L : PacketRequest m n k b}, L.GrowthExtension ((derivRaised D K r'').overlay R₂) →
        L.labels ⊆ (derivRaised D K r'').labels ∧
          (∀ u ∈ L.domainUses, u ∈ (derivRaised D K r'').domainUses) ∧
          (∀ t ∈ L.transitions, t ∈ (derivRaised D K r'').transitions) ∧
          L.derivatives ⊆ (derivRaised D K r'').derivatives := by
      intro L hL
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact ⟨hl, hu, ht, hd⟩
    have hOv := (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
    have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
        (S'.family.test q).geometry.room sign j = (S₂.family.test q).geometry.room sign j :=
      (S₂.family.test q).weaken_room_of_backstep hOv rfl sign j
    have floor' : S'.StartFloor := hFloor₂.mono fun q hq =>
      hq.trans ((S₂.family.test q).commonStart_le_weakenCut hOv)
    have phase' : UniformHorizontalPhase S'.family := by
      unfold UniformHorizontalPhase
      simp only [rooms]
      exact hPhase₂
    refine ⟨S', ?_, floor', ?_, ?_, hClock₂, phase',
      ⟨⟨R₂, S₂, hImg, hCert₂⟩, ?_⟩, ?_, ?_⟩
    · intro q
      obtain ⟨B, hB⟩ := hExact₂ q
      have hr := S'.request q
      have hf : HEq ((derivAvailability_def D K reads).state (S'.history q)).family
          (S'.family.reindex (fun _ : Unit => q)) :=
        derivFamily_heq_of_base D K (D.availability.state (S₂.history q)) S₂.family
          S₂.evaluation q B hB hpr (S'.history q).prep_refines
      have he : HEq ((derivAvailability_def D K reads).state (S'.history q)).evaluation
          (fun _ : Unit => S'.evaluation q) :=
        derivEval_heq_of_base D K (D.availability.state (S₂.history q)) S₂.family S₂.evaluation q
          B hB hpr (S'.history q).prep_refines
      exact packetPathState_exact_of_heq _ _ _ hr hf he
    · intro q
      have hbase : (S.history q).baseHistory = S₀.history q := hImage.1 q
      have hRbase : (D.availability.state (S.history q).baseHistory).request = R₀ := by
        rw [hbase]; exact S₀.request q
      have hTbase : HEq ((D.availability.state (S.history q).baseHistory).family.test ())
          (S₀.family.test q) := by
        rw [hbase]; exact S₀.tests q
      have hcastBase := cast_family_test
        ((D.availability.state (S.history q).baseHistory).family) (S₀.family.test q) hRbase hTbase
      have hpathBase := cast_family_samePath
        ((D.availability.state (S.history q).baseHistory).family) hRbase
      have hanchorBase := cast_family_anchor
        ((D.availability.state (S.history q).baseHistory).family) hRbase
      have hRS : ((derivAvailability_def D K reads).state (S.history q)).request = R := S.request q
      have hTS : HEq (((derivAvailability_def D K reads).state (S.history q)).family.test ())
          (S.family.test q) := S.tests q
      have hcastS := cast_family_test
        (((derivAvailability_def D K reads).state (S.history q)).family) (S.family.test q) hRS hTS
      have hpathS := cast_family_samePath
        (((derivAvailability_def D K reads).state (S.history q)).family) hRS
      have hanchorS := cast_family_anchor
        (((derivAvailability_def D K reads).state (S.history q)).family) hRS
      have hpathBase' : SamePacketPath
          ((D.availability.state (S.history q).baseHistory).family.test ())
          (S₀.family.test q) := by
        rw [hcastBase] at hpathBase
        exact hpathBase
      have hpathS' : SamePacketPath (S.family.test q)
          (((derivAvailability_def D K reads).state (S.history q)).family.test ()) := by
        have h1 := hpathS
        rw [hcastS] at h1
        exact samePacketPath_symm h1
      refine ⟨samePacketPath_trans hpathS' (SamePacketPath.weaken
        (PacketRequest.overlay_refines_right
          ((K.evaluationMap.refines (derivRaised D K (S.history q).request)).trans
            (S.history q).prep_refines))
        (PacketRequest.overlay_refines_right
          ((K.evaluationMap.refines (derivRaised D K r'')).trans hpr))
        (samePacketPath_trans hpathBase' (hSucc₂ q).1)), ?_, ?_, ?_⟩
      · calc
          (S'.family.test q).workingAnchor = (S₂.family.test q).workingAnchor := rfl
          _ = (S₀.family.test q).workingAnchor + shift := (hSucc₂ q).2.1
          _ = ((hRbase ▸ (D.availability.state (S.history q).baseHistory).family).test ()).workingAnchor
              + shift := by rw [← hcastBase]
          _ = ((D.availability.state (S.history q).baseHistory).family.test ()).workingAnchor
              + shift := by rw [← hanchorBase]
          _ = (((derivAvailability_def D K reads).state (S.history q)).family.test ()).workingAnchor
              + shift := by rw [← derivState_anchor D K reads (S.history q)]
          _ = ((hRS ▸ ((derivAvailability_def D K reads).state (S.history q)).family).test ()).workingAnchor
              + shift := by rw [hanchorS]
          _ = (S.family.test q).workingAnchor + shift := by rw [hcastS]
      · calc
          (S'.evaluation q).lift = (S₂.evaluation q).lift :=
            K.evaluationMap.evaluateOverlay_lift _ _
          _ = (S₀.evaluation q).lift := (hSucc₂ q).2.2.1
          _ = ((D.availability.state (S₀.history q)).evaluation ()).lift := (S₀.lifts q).symm
          _ = (((derivAvailability_def D K reads).state (S.history q)).evaluation ()).lift := by
            rw [← hbase]
            exact (K.evaluationMap.evaluateOverlay_lift _ _).symm
          _ = (S.evaluation q).lift := S.lifts q
      · intro sign j hj
        have hj0 : j ∈ R₀.retainedJoins := by
          rw [hReq] at hj
          simpa [PacketRequest.overlay] using hj
        rcases (hSucc₂ q).2.2.2 sign j hj0 with ⟨heps, hgood, hcollar⟩
        have hepsS : (S.family.test q).geometry.epsilon j = (S₀.family.test q).geometry.epsilon j := by
          rw [← hcastS, ← cast_family_epsilon
            (((derivAvailability_def D K reads).state (S.history q)).family) hRS j,
            derivState_epsilon D K reads (S.history q) j,
            cast_family_epsilon ((D.availability.state (S.history q).baseHistory).family) hRbase j,
            hcastBase]
        have hstartS : ((S.family.test q).geometry.room sign j).start =
            ((S₀.family.test q).geometry.room sign j).start := by
          rw [← hcastS, ← cast_family_start
            (((derivAvailability_def D K reads).state (S.history q)).family) hRS sign j,
            derivState_start D K reads (S.history q) sign j,
            cast_family_start ((D.availability.state (S.history q).baseHistory).family) hRbase sign j,
            hcastBase]
        have hgoodS : ∀ u, ((S.family.test q).geometry.room sign j).good u =
            ((S₀.family.test q).geometry.room sign j).good u := by
          intro u
          rw [← hcastS, ← cast_family_good
            (((derivAvailability_def D K reads).state (S.history q)).family) hRS sign j u,
            derivState_good D K reads (S.history q) sign j u,
            cast_family_good ((D.availability.state (S.history q).baseHistory).family) hRbase sign j u,
            hcastBase]
        have hcollarS : ((S.family.test q).geometry.room sign j).collar =
            ((S₀.family.test q).geometry.room sign j).collar := by
          rw [← hcastS, ← cast_family_collar
            (((derivAvailability_def D K reads).state (S.history q)).family) hRS sign j,
            derivState_collar D K reads (S.history q) sign j,
            cast_family_collar ((D.availability.state (S.history q).baseHistory).family) hRbase sign j,
            hcastBase]
        refine ⟨?_, ?_, ?_⟩
        · rw [show (S'.family.test q).geometry.epsilon j = (S₂.family.test q).geometry.epsilon j from rfl,
            hepsS]
          exact heps
        · intro u huS' huS
          have hu2 : ((S₂.family.test q).geometry.room sign j).start < u := by
            rw [rooms] at huS'
            exact huS'
          have hu0 : ((S₀.family.test q).geometry.room sign j).start < u := by
            rwa [hstartS] at huS
          have hEq := hgood u hu2 hu0
          rw [show ((S'.family.test q).geometry.room sign j).good u =
              ((S₂.family.test q).geometry.room sign j).good u from rfl, hgoodS]
          exact hEq
        · intro z hz hstart
          have hz2 : z ∈ ((S₂.family.test q).geometry.room sign j).collar := by
            rw [rooms] at hz
            exact hz
          have hs0 : ((S₀.family.test q).geometry.room sign j).start < z.re := by
            rwa [hstartS] at hstart
          rw [hcollarS]
          exact hcollar z hz2 hs0
    · intro e he
      obtain ⟨e₀, he₀, heEq₀⟩ := hImage.2.2 e he
      obtain ⟨t, ht, htEq⟩ := hExpr₂ e₀ he₀
      exact ⟨t, ht, heEq₀.trans htEq⟩
    · intro L hL
      rcases hitemsR'' hL with ⟨hl, hu, ht, hd⟩
      exact derivOverlay_labelGrowth D K S₂ hpr hGEprep hGrowth₂ hl hu ht hd
    · intro L hL
      rcases growthExtension_items_raised D K hL with ⟨hl, hu, ht, hd⟩
      refine ⟨derivOverlay_labelGrowth D K S₂ hpr hGEprep hGrowth₂ hl hu ht hd, ?_⟩
      intro q
      exact derivHistory_state_growth D K (S'.history q) hGEprep
        (fun L' hL' => (hGrowth₂ L' hL').2 q) hl hu ht hd
    · intro htrack i sign j z hz
      rw [rooms i sign j] at hz
      have hz₀ := hRooms₂ htrack i sign j hz
      have hbaseHist : (S.history i).baseHistory = S₀.history i := hImage.1 i
      have hRbase : (D.availability.state (S.history i).baseHistory).request = R₀ := by
        rw [hbaseHist]; exact S₀.request i
      have hTbase : HEq ((D.availability.state (S.history i).baseHistory).family.test ())
          (S₀.family.test i) := by rw [hbaseHist]; exact S₀.tests i
      have hcastBase := cast_family_test
        ((D.availability.state (S.history i).baseHistory).family) (S₀.family.test i) hRbase hTbase
      have hRS : ((derivAvailability_def D K reads).state (S.history i)).request = R := S.request i
      have hTS : HEq (((derivAvailability_def D K reads).state (S.history i)).family.test ())
          (S.family.test i) := S.tests i
      have hcastS := cast_family_test
        (((derivAvailability_def D K reads).state (S.history i)).family) (S.family.test i) hRS hTS
      rw [← hcastS, ← cast_test_room_domain _ hRS sign j,
        derivState_room_domain D K reads (S.history i) sign j,
        cast_test_room_domain _ hRbase sign j, hcastBase]
      exact hz₀

private theorem deriv_rebase (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    CertifiedRebaseClause (derivAvailability_def D K reads)
      D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)
      (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
        DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)) := by
  intro R S hS R' hLater hHeld hVal hFit hBackground
  have hD : RebaseRoomsClause D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified False := by
    intro R₀ S₀ hS₀ R₀' hL₀ hK₀ hV₀ hF₀ hB₀
    obtain ⟨R'', a1, a2, a3, a4, a5, minShift, hmin, hback, hfam⟩ :=
      D.uniform_forward_anchors.forward_families.rebase R₀ S₀ hS₀ R₀' hL₀ hK₀ hV₀ hF₀ hB₀
    refine ⟨R'', a1, a2, a3, a4, a5, minShift, hmin, hback, fun shift hshift => ?_⟩
    obtain ⟨S', x1, x2, x3, x4, x5, x6, x7, x8⟩ := hfam shift hshift
    exact ⟨S', x1, x2, x3, x4, x5, x6, x7, x8, fun h => h.elim⟩
  obtain ⟨R'', a1, a2, a3, a4, a5, minShift, hmin, hback, hfam⟩ :=
    deriv_rebaseWith D K reads False hD R S hS R' hLater hHeld hVal hFit hBackground
  refine ⟨R'', a1, a2, a3, a4, a5, minShift, hmin, hback, fun shift hshift => ?_⟩
  obtain ⟨S', x1, x2, x3, x4, x5, x6, x7, x8, -⟩ := hfam shift hshift
  exact ⟨S', x1, x2, x3, x4, x5, x6, x7, x8⟩

/-- The derivative datum keeps the rebase with nested angular rooms of its packet's datum: the rebased family is the
image of the packet's rebased family, whose rooms it has, and the certified family has the rooms of the packet's family
it is the image of. Source: `03-separation.tex:91–112,1211–1299`; `04-calculus.tex:245–313`. -/
theorem deriv_rebaseRooms (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hD : RebaseRoomsClause D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True) :
    RebaseRoomsClause (derivAvailability_def D K reads)
      D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)
      (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
        DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)) True :=
  deriv_rebaseWith D K reads True hD



/-- The family clauses of the derivative packet.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374; 04-calculus.tex:245–313. -/
theorem deriv_forwardFamilies (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    ForwardFamilyClauses (derivAvailability_def D K reads) D.uniform_forward_anchors.rateConstant
      (derivGrowthBound D K)
      (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
        DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant
        (derivGrowthBound D K)) := by
  exact ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _ (deriv_rebase D K reads), deriv_probes D K reads, deriv_aimed D K reads, deriv_rebase D K reads⟩

end Hilbert16.IndependentDerivatives
