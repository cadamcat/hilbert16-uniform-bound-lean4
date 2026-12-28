import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanShape
import Hilbert16.OwningSymbols.Pending.PreparedNextHeld
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-!
# Histories of the derivative core

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,245–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The source working request of a derivative plan. -/
def derivSrc (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  (derivControlPlan K R).working

/-- The side weight by which the control request is raised. -/
def derivRaise (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : ℝ :=
  K.evaluationMap.sideNeed (derivSrc K R)
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R)))

/-- The raised control request at which the transports are applied. -/
def derivRaised (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (derivSrc K R).raiseSideWeight (derivRaise D K R)

theorem derivRaisedPrep_eq (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    K.evaluationMap.prepare (derivRaised D K R) = derivBaseRequest D K R :=
  K.evaluationMap.prepare_raiseSideWeight _ _

theorem derivSrc_growthExtension (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (derivSrc K R) :=
  ⟨(derivControlPlan K R).refines, rfl, Finset.Subset.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Raising the side weight keeps refinement. -/
private theorem PacketRequest_Refines_raiseSideWeight {L R : PacketRequest m n k b} (h : L.Refines R)
    (W : ℝ) : (L.raiseSideWeight W).Refines (R.raiseSideWeight W) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg⟩
  exact ⟨hl, hj, hd, hu, max_le_max hw le_rfl, he, ht, hn, hjet, hT, hb, hs, hg⟩

theorem derivRaised_refines (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.Refines (derivRaised D K R) :=
  (derivControlPlan K R).refines.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines

theorem derivRaised_growthExtension (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (derivRaised D K R) :=
  (derivSrc_growthExtension K R).trans (PacketRequest.growthExtension_raiseSideWeight _ _)

structure DerivHistory (D : PacketData C) (K : DerivativeConstruction C S slot) where
  request : PacketRequest m n k b
  baseHistory : D.availability.History
  prep_refines : (K.evaluationMap.prepare (derivRaised D K request)).Refines
    (D.availability.state baseHistory).request
  joins_eq : (D.availability.state baseHistory).request.retainedJoins = request.retainedJoins
  growth : PacketLabelGrowth (D.availability.state baseHistory).family
    (D.availability.state baseHistory).evaluation
    (K.evaluationMap.prepare (derivRaised D K request))
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K request)))

namespace DerivHistory

variable {D : PacketData C} {K : DerivativeConstruction C S slot}

def workingRequest (h : DerivHistory D K) : PacketRequest m n k b :=
  (derivRaised D K h.request).overlay (D.availability.state h.baseHistory).request

def family (h : DerivHistory D K) : ControlledPacketTests F b h.workingRequest Unit :=
  (D.availability.state h.baseHistory).family.weaken
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl

def evaluation (h : DerivHistory D K) :
    ∀ u, PacketEvaluation K.core (h.family.test u) :=
  fun u => K.evaluationMap.evaluateOverlay h.prep_refines
    ((D.availability.state h.baseHistory).evaluation u)

theorem side (h : DerivHistory D K) :
    K.evaluationMap.sideNeed (derivRaised D K h.request)
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K h.request))) ≤
      (derivRaised D K h.request).minimumSideWeight := by
  change K.evaluationMap.sideNeed ((derivSrc K h.request).raiseSideWeight _) _ ≤
    max (derivSrc K h.request).minimumSideWeight (derivRaise D K h.request)
  rw [K.evaluationMap.sideNeed_raiseSideWeight]
  exact le_max_right _ _

def state (h : DerivHistory D K) : PacketPathState K.core where
  request := h.workingRequest
  family := h.family
  evaluation := h.evaluation
  bounds := (K.evaluationMap.boundsOfBase Unit _ _ h.prep_refines
    (D.availability.state h.baseHistory).family
    (D.availability.state h.baseHistory).evaluation _
    (D.availability.state h.baseHistory).bounds
    h.growth h.side).choose

private theorem room (h : DerivHistory D K) (sign : Bool) (j : Fin m) :
    (h.state.family.test ()).geometry.room sign j =
      ((D.availability.state h.baseHistory).family.test ()).geometry.room sign j :=
  ((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl sign j

end DerivHistory

def derivNextRequest (D : PacketData C) (K : DerivativeConstruction C S slot)
    (Q R' : PacketRequest m n k b) : PacketRequest m n k b :=
  (laterWordRequestJoin Q (K.evaluationMap.prepare (derivSrc K R'))).raiseSideWeight
    (derivRaise D K R')

theorem derivPrep_growthExtension_next (D : PacketData C) (K : DerivativeConstruction C S slot)
    (Q R' : PacketRequest m n k b) :
    (K.evaluationMap.prepare (derivSrc K R')).GrowthExtension
      (derivNextRequest D K Q R') :=
  ⟨(laterWordRequestJoin_refines_right Q _).trans
      (PacketRequest.growthExtension_raiseSideWeight _ _).refines,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem derivRaisedPrep_growthExtension_next (D : PacketData C) (K : DerivativeConstruction C S slot)
    (Q R' : PacketRequest m n k b) :
    (K.evaluationMap.prepare (derivRaised D K R')).GrowthExtension
      (derivNextRequest D K Q R') := by
  rw [derivRaisedPrep_eq]
  exact ⟨PacketRequest_Refines_raiseSideWeight (laterWordRequestJoin_refines_right Q _) _,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem derivNextRequest_laterExtension {D : PacketData C} {K : DerivativeConstruction C S slot}
    (h : DerivHistory D K) (R' : PacketRequest m n k b) (hr : LaterRequestExtension h.workingRequest R') :
    LaterRequestExtension (D.availability.state h.baseHistory).request
      (derivNextRequest D K (D.availability.state h.baseHistory).request R') := by
  have h0 := LaterRequestExtension.of_controlsLoose
    (PacketRequest.overlay_controls (derivRaised D K h.request)
      (D.availability.state h.baseHistory).request)
    (derivPrepared_controlsLoose K R') hr
    ((K.evaluationMap.prepare_transitions (derivSrc K R') (derivRaised D K h.request)).keeps (P := h.workingRequest) (P' := R')
      hr.2.2.2.2.2.2 Finset.Subset.rfl h.prep_refines.2.2.2.2.2.2.1)
  exact ⟨h0.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines, h0.2⟩

/-- An old native state already pays the prepared words when the outer words are kept. -/
theorem derivNextPreparedWords {D : PacketData C} {S : OwningDerivativeSymbols C}
    {slot : ComplexDerivativeSlot (n + k)} {K : DerivativeConstruction C S slot}
    (reads : PreparationReadsWords K.evaluationMap.prepare) (h : DerivHistory D K) (R' : PacketRequest m n k b)
    (kept : WordsKept h.workingRequest R') :
    let base := (D.availability.state h.baseHistory).request
    WordsKept base (derivNextRequest D K base R') := by
  intro base joined
  have subset : (derivSrc K R').derivatives ⊆ (derivSrc K h.request).derivatives :=
    kept joined
  have paid : (K.evaluationMap.prepare (derivSrc K h.request)).derivatives ⊆ base.derivatives := by
    have href := h.prep_refines
    rw [derivRaised, K.evaluationMap.prepare_raiseSideWeight] at href
    exact href.2.2.1
  change base.derivatives ∪ (K.evaluationMap.prepare (derivSrc K R')).derivatives ⊆ base.derivatives
  exact Finset.union_subset Finset.Subset.rfl ((reads subset).trans paid)

/-- The native state of a derivative history pays the next prepared request at
its held joins. The earlier source plan has the fixed zero items.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313,356–402. -/
theorem derivNextPreparedDemands {D : PacketData C} {K : DerivativeConstruction C S slot}
    (reads : PreparationReadsWords K.evaluationMap.prepare) (h : DerivHistory D K) (R' : PacketRequest m n k b)
    (kept : HeldDemandsKept h.workingRequest R') :
    let base := (D.availability.state h.baseHistory).request
    HeldDemandsKept base (derivNextRequest D K base R') := by
  intro base
  have source : HeldDemandsKept (derivSrc K h.workingRequest) (derivSrc K R') :=
    buildInitialSourcePlan_heldDemandsKept K.core kept
  have zeros : ListsFixedZeros C (derivSrc K h.workingRequest) :=
    (listsFixedZeros_buildInitialSourcePlan K.core h.workingRequest).of_core C
  have items := (K.evaluationMap.nextHeld h.prep_refines
    (Hilbert16.OrdinaryPacketPackages.buildInitialSourcePlan_overlay_sameShape K.core h.request base
      (derivRaise D K h.request)) rfl Finset.Subset.rfl zeros source).raiseSideWeight
        (derivRaise D K R')
  exact ⟨derivNextPreparedWords reads h R' kept.words, items.1, items.2⟩

#print axioms derivNextPreparedDemands

def derivHistoryNext {D : PacketData C} {K : DerivativeConstruction C S slot}
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : DerivHistory D K) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (kept : HeldDemandsKept h.workingRequest R') : DerivHistory D K :=
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  let hr_base := derivNextRequest_laterExtension h R' hr
  let nativeDemands := derivNextPreparedDemands reads h R' kept
  let b' := V.next h.baseHistory _ hr_base nativeDemands
  { request := R'
    baseHistory := b'
    prep_refines := (derivRaisedPrep_growthExtension_next D K Q R').refines.trans
      (V.requested h.baseHistory _ hr_base nativeDemands)
    joins_eq := (V.extension_joins h.baseHistory _ hr_base nativeDemands).trans
      ((laterWordRequestJoin_retainedJoins Q _).trans
        (derivPrepared_controlsLoose K R').retainedJoins)
    growth := by
      have hg := D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeDemands _
        (derivPrep_growthExtension_next D K Q R')
      rw [derivRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight hg }

theorem derivProducedHistories (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b)
    (T : PacketTargets K.core (derivPlan D K R).working)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I_C : IndependentAnchorTests
        (T.ofRestrictionSmaller K.restriction
          (show ((derivSrc K R).overlay (D.plan (derivBaseRequest D K R)).working).ordinary.smaller ⊆
            (D.plan (derivBaseRequest D K R)).working.ordinary.smaller from Set.Subset.rfl))
        (D.plan (derivBaseRequest D K R)).comparisons)
      (history : ℕ → DerivHistory D K),
      Nonempty (OrdinaryAnchorProfileData I_C) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I_C.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I_C.family I_C.evaluation) ∧
      Nonempty (UniformAnchorGeometry I_C) ∧ I_C.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I_C.family.test q).geometry.commonStart < u →
        (I_C.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I_C.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension (derivBaseRequest D K R) →
        PacketLabelGrowth I_C.family I_C.evaluation L (D.uniform_forward_anchors.growthBound L)) ∧
      ∀ q, (history q).request = R ∧
        (D.availability.state (history q).baseHistory).request =
          (D.plan (derivBaseRequest D K R)).working ∧
        HEq ((D.availability.state (history q).baseHistory).family.test ()) (I_C.family.test q) ∧
        ((D.availability.state (history q).baseHistory).evaluation ()).lift =
          (I_C.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension (derivBaseRequest D K R) →
          PacketLabelGrowth (D.availability.state (history q).baseHistory).family
            (D.availability.state (history q).baseHistory).evaluation L
            (D.uniform_forward_anchors.growthBound L) := by
  let base := derivBaseRequest D K R
  obtain ⟨I_C, hProfile, hsub, hB, hG, hU, hrate, hgrowth, history_C, hh⟩ :=
    D.uniform_forward_anchors.subspace_produce pd Mc base
      (T.ofRestrictionSmaller K.restriction
        (show ((derivSrc K R).overlay (D.plan base).working).ordinary.smaller ⊆
          (D.plan base).working.ordinary.smaller from Set.Subset.rfl)) hT
  have hext : (K.evaluationMap.prepare (derivSrc K R)).GrowthExtension (derivBaseRequest D K R) :=
    PacketRequest.growthExtension_raiseSideWeight _ _
  let history : ℕ → DerivHistory D K := fun q =>
    { request := R
      baseHistory := history_C q
      prep_refines := by
        rw [(hh q).1, derivRaisedPrep_eq]
        exact (D.plan base).refines
      joins_eq := by
        rw [(hh q).1]
        exact (D.availability.initial_joins base).trans
          (derivPrepared_controlsLoose K R).retainedJoins
      growth := by
        rw [derivRaisedPrep_eq]
        exact PacketLabelGrowth.raiseSideWeight ((hh q).2.2.2 _ hext) }
  exact ⟨I_C, history, hProfile, hsub, hB, hG, hU, hrate, hgrowth, fun q => ⟨rfl, (hh q).1, (hh q).2.1,
    (hh q).2.2.1, (hh q).2.2.2⟩⟩

/-- Use the differentiated bounds on the selected anchor family to supply
its common coverage threshold. The evaluation, inputs and lifts are unchanged.
Source: 03-separation.tex:1335–1354,1380–1392 and 04-calculus.tex:46–77,356–402. -/
def derivativeOverlayAnchors {Q : PacketCore Tag F n b}
    {L O : PacketRequest m n k b} {targets : PacketTargets Q (L.overlay O)}
    {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : LooseEvaluationMap C Q) (hMO : (M.prepare L).Refines O)
    (I : IndependentAnchorTests
      (targets.ofRestrictionSmaller P
        (show (L.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions)
    (B : DifferentiatedPacketBounds
      (I.family.weaken (PacketRequest.overlay_refines_right ((M.refines L).trans hMO)) rfl)
      (fun q => M.evaluateOverlay hMO (I.evaluation q))) :
    IndependentAnchorTests targets expressions :=
  I.ofEvaluation (PacketRequest.overlay_refines_right ((M.refines L).trans hMO)) rfl rfl rfl rfl
    (fun q => M.evaluateOverlay hMO (I.evaluation q))
    (fun q sign => congrFun (congrFun (M.evaluateOverlay_lift hMO (I.evaluation q)) sign) _)
    ⟨B.threshold, B.threshold_expressions, B.coverage⟩

def derivAvailability_def (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    PacketAvailability K.core (derivPlan D K) where
  History := DerivHistory D K
  state := DerivHistory.state
  free_rules h := D.availability.free_rules h.baseHistory
  next := derivHistoryNext reads
  requested h R' hr words := PacketRequest.overlay_refines_left (derivRaised_refines D K R')
    ((K.evaluationMap.refines _).trans (derivHistoryNext reads h R' hr words).prep_refines)
  compatible h R' hr words := LaterRequestExtension.overlay_step hr
    (D.availability.compatible h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words))
    (derivRaised_refines D K R') (fun _ ht _ => ht)
  initial_joins R := (D.availability.initial_joins _).trans
    (derivPrepared_controlsLoose K R).retainedJoins
  extension_joins h R' hr words := (derivHistoryNext reads h R' hr words).joins_eq
  clock_expression h :=
    h.family.logarithm_comparisons ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
  gap_expressions h j l hjl := h.family.gap_comparisons j l hjl
  same_path h R' hr words :=
    D.availability.same_path h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words)
  anchor h R' hr words := D.availability.anchor h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words)
  lifts h R' hr words := by
    change (K.evaluationMap.evaluateOverlay _ _).lift =
      (K.evaluationMap.evaluateOverlay _ _).lift
    rw [LooseEvaluationMap.evaluateOverlay_lift,
      LooseEvaluationMap.evaluateOverlay_lift]
    exact D.availability.lifts h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words)
  joins h R' hr words sign j hj := by
    rw [DerivHistory.room, DerivHistory.room]
    exact D.availability.joins h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words) sign j hj
  join_collars h R' hr words sign j hj := by
    rw [DerivHistory.room, DerivHistory.room]
    exact D.availability.join_collars h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words) sign j hj
  collar_window h R' hr words :=
    ((derivPrepared_controlsLoose K R').collarWindowConstant).symm.le.trans
      (D.availability.collar_window h.baseHistory _ (derivNextRequest_laterExtension h R' hr)
      (derivNextPreparedDemands reads h R' words))
  through_anchors R T := by
    let M := K.evaluationMap
    let P := K.restriction
    let base := derivBaseRequest D K R
    let Q := (D.plan base).working
    obtain ⟨I_C, history, -, -, ⟨B_C⟩, -, -, -, hgrowth_C, hh⟩ := derivProducedHistories D K R T 0 Fin.elim0
      (fun _ e => e.elim0)
    have hPO' : (M.prepare (derivRaised D K R)).Refines Q := by
      rw [derivRaisedPrep_eq]
      exact (D.plan base).refines
    have hG : PacketLabelGrowth I_C.family I_C.evaluation (M.prepare (derivRaised D K R))
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R))) := by
      rw [derivRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight
        (hgrowth_C _ (PacketRequest.growthExtension_raiseSideWeight _ _))
    have hside := DerivHistory.side (history 0)
    rw [(hh 0).1] at hside
    obtain ⟨bounds⟩ :=
      M.boundsOfBase ℕ (derivRaised D K R) Q hPO' I_C.family I_C.evaluation _ B_C hG hside
    refine ⟨derivativeOverlayAnchors (L := derivRaised D K R) (targets := T) P M hPO' I_C bounds,
      history, fun q => ⟨?_, ?_, ?_⟩⟩
    · change (derivRaised D K (history q).request).overlay
        (D.availability.state (history q).baseHistory).request = (derivSrc K R).overlay Q
      rw [(hh q).1, (hh q).2.1]
      rfl
    · exact PacketTest.weaken_heq (hh q).2.1
        (by
          change (derivRaised D K (history q).request).overlay
            (D.availability.state (history q).baseHistory).request = (derivSrc K R).overlay Q
          rw [(hh q).1, (hh q).2.1]
          rfl)
        (hh q).2.2.1
        (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
        (PacketRequest.overlay_refines_right ((M.refines _).trans hPO'))
    · change (M.evaluateOverlay (history q).prep_refines
          ((D.availability.state (history q).baseHistory).evaluation ())).lift =
        (M.evaluateOverlay hPO' (I_C.evaluation q)).lift
      exact (M.evaluateOverlay_lift (history q).prep_refines _).trans
        ((hh q).2.2.2.1.trans (M.evaluateOverlay_lift hPO' _).symm)

theorem derivSubspaceProduce (D : PacketData C) (K : DerivativeConstruction C S slot)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets K.core (derivPlan D K R).working)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (derivPlan D K R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (derivGrowthBound D K L)) ∧
      ∃ history : ℕ → DerivHistory D K, ∀ q,
        (history q).state.request =
          (derivPlan D K R).working ∧
        HEq ((history q).state.family.test ())
          (I.family.test q) ∧
        ((history q).state.evaluation ()).lift =
          (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth (history q).state.family
            (history q).state.evaluation L
            (derivGrowthBound D K L) := by
  let M := K.evaluationMap
  let P := K.restriction
  let S' := derivRaised D K R
  let base := derivBaseRequest D K R
  let Q := (D.plan base).working
  obtain ⟨I_C, history, ⟨profile⟩, hsub, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, hh⟩ :=
    derivProducedHistories D K R T pd Mc hT
  have hPO' : (M.prepare S').Refines Q := by
    rw [derivRaisedPrep_eq]
    exact (D.plan base).refines
  have hG : PacketLabelGrowth I_C.family I_C.evaluation (M.prepare S')
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K R))) := by
    rw [derivRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (hgrowth_C _ (PacketRequest.growthExtension_raiseSideWeight _ _))
  have hprepL : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
      (M.prepare L).GrowthExtension base := by
    intro L hL
    have h := M.prepare_growthExtension L S' (hL.trans (derivRaised_growthExtension D K R))
    rw [derivRaisedPrep_eq] at h
    exact h
  have hside := DerivHistory.side (history 0)
  rw [(hh 0).1] at hside
  obtain ⟨bounds⟩ := M.boundsOfBase ℕ S' Q hPO' I_C.family I_C.evaluation _ B_C hG hside
  let I := derivativeOverlayAnchors (L := S') (targets := T) P M hPO' I_C bounds
  refine ⟨I,
    ordinaryAnchorProfileData_transport I_C I profile rfl rfl
      (fun q _ _ _ hz => (I_C.family.test q).weaken_domain_subset
        (PacketRequest.overlay_refines_right ((M.refines S').trans hPO')) hz) (fun _ => le_rfl) (fun _ => rfl)
      (fun _ => le_rfl) profile.values,
    fun q z hz => hsub q z hz, ⟨bounds⟩,
    ⟨G_C.ofSameGeometry (I' := I)
      (fun q => (I_C.family.test q).weaken_commonStart_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines S').trans hPO')) rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) le_rfl⟩,
    hU_C.weaken (PacketRequest.overlay_refines_right ((M.refines S').trans hPO')) rfl,
    fun q i u hu => hrate_C q i u
      (((I_C.family.test q).commonStart_le_weakenCut (PacketRequest.overlay_refines_right ((M.refines S').trans hPO'))).trans_lt hu),
    fun L hL => M.growthOfBase ℕ S' Q hPO' I_C.family I_C.evaluation L _
      (hL.trans (derivRaised_growthExtension D K R)) (hgrowth_C _ (hprepL L hL)),
    history, fun q => ⟨?_, ?_, ?_, ?_⟩⟩
  · change (derivRaised D K (history q).request).overlay
      (D.availability.state (history q).baseHistory).request = (derivSrc K R).overlay Q
    rw [(hh q).1, (hh q).2.1]
    rfl
  · exact PacketTest.weaken_heq (hh q).2.1
      (by
        change (derivRaised D K (history q).request).overlay
          (D.availability.state (history q).baseHistory).request = (derivSrc K R).overlay Q
        rw [(hh q).1, (hh q).2.1]
        rfl)
      (hh q).2.2.1
      (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
      (PacketRequest.overlay_refines_right ((M.refines S').trans hPO'))
  · change (M.evaluateOverlay (history q).prep_refines
        ((D.availability.state (history q).baseHistory).evaluation ())).lift =
      (M.evaluateOverlay hPO' (I_C.evaluation q)).lift
    exact (M.evaluateOverlay_lift (history q).prep_refines _).trans
      ((hh q).2.2.2.1.trans (M.evaluateOverlay_lift hPO' _).symm)
  · intro L hL
    have hr : (history q).request = R := (hh q).1
    exact M.growthOfBase Unit _ _ (history q).prep_refines
      (D.availability.state (history q).baseHistory).family
      (D.availability.state (history q).baseHistory).evaluation L _
      (hL.trans (hr ▸ derivRaised_growthExtension D K (history q).request))
      ((hh q).2.2.2.2 _ (hprepL L hL))

private theorem representativeAt_value_eq_of_eq {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {lift₁ lift₂ : Tag} {x : ComplexSpace d}
    (hg : g₁ = g₂) (hlift : lift₁ = lift₂)
    (r₁ : RepresentativeAt g₁ lift₁ x) (r₂ : RepresentativeAt g₂ lift₂ x) :
    r₁.value = r₂.value := by
  cases hg
  cases hlift
  exact g₁.overlap r₁.representative r₂.representative
    (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩

def derivRegimeWitness (D : PacketData C) (K : DerivativeConstruction C S slot) :
    PacketRegimeWitness K.core where
  point := D.regime.point
  admissible q := K.room (D.regime.admissible q)
  ordinary_converges := D.regime.ordinary_converges
  flag := D.regime.flag
  flag_saturated := D.regime.flag_saturated
  flag_scale q i := by
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : K.core.logarithm true K.core.firstBand i = C.logarithm true C.firstBand i := by
      rw [K.restriction.logarithm, hband]
    have hlift : K.core.realLift (D.regime.point q) = C.realLift (D.regime.point q) :=
      congrFun K.restriction.lift (D.regime.point q)
    have heq := representativeAt_value_eq_of_eq hg hlift
      (K.core.realLogarithm (D.regime.point q) (K.room (D.regime.admissible q)) i)
      (C.realLogarithm (D.regime.point q) (D.regime.admissible q) i)
    rw [D.regime.flag_scale q i, heq]
  flag_background q i := by
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : K.core.background true K.core.firstBand i = C.background true C.firstBand i := by
      rw [K.restriction.background, hband]
    have hlift : K.core.realLift (D.regime.point q) = C.realLift (D.regime.point q) :=
      congrFun K.restriction.lift (D.regime.point q)
    have heq := representativeAt_value_eq_of_eq hg hlift
      (K.core.realBackground (D.regime.point q) (K.room (D.regime.admissible q)) i)
      (C.realBackground (D.regime.point q) (D.regime.admissible q) i)
    rw [D.regime.flag_background q i, heq]

end Hilbert16.IndependentDerivatives
