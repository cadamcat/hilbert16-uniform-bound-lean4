import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Bounded histories on monotone derivative plans

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

theorem derivativeMonotoneHistory_room {D : PacketData C} {K : DerivativeConstruction C S slot}
    (h : DerivativeMonotoneHistory D K) (sign : Bool) (j : Fin m) :
    (h.state.family.test ()).geometry.room sign j =
      ((D.availability.state h.baseHistory).family.test ()).geometry.room sign j :=
  ((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl sign j

/-- At the prepared request the overlay evaluates the original anchors
on the selected derivative's covered region.
Source: 03-separation.tex:91–147,1335–1392 and 04-calculus.tex:46–77,356–402. -/
def derivativeMonotoneAvailability (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) :
    PacketAvailability K.core (derivativeMonotonePlan D K) where
  History := DerivativeMonotoneHistory D K
  state := DerivativeMonotoneHistory.state
  free_rules h := D.availability.free_rules h.baseHistory
  next := derivativeMonotoneHistoryNext reads
  requested h R' hr words := PacketRequest.overlay_refines_left (derivativeMonotoneRaised_refines D K R')
    ((K.evaluationMap.refines _).trans (derivativeMonotoneHistoryNext reads h R' hr words).prep_refines)
  compatible h R' hr words := LaterRequestExtension.overlay_step hr
    (D.availability.compatible h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
      (derivativeMonotoneNextPreparedDemands reads h R' words))
    (derivativeMonotoneRaised_refines D K R') (fun _ ht _ => ht)
  initial_joins R := (D.availability.initial_joins _).trans
    (derivativeMonotonePrepared_controlsLoose K R).retainedJoins
  extension_joins h R' hr words := (derivativeMonotoneHistoryNext reads h R' hr words).joins_eq
  clock_expression h :=
    h.family.logarithm_comparisons ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
  gap_expressions h j l hjl := h.family.gap_comparisons j l hjl
  same_path h R' hr words :=
    D.availability.same_path h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
      (derivativeMonotoneNextPreparedDemands reads h R' words)
  anchor h R' hr words := D.availability.anchor h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
      (derivativeMonotoneNextPreparedDemands reads h R' words)
  lifts h R' hr words := by
    change (K.evaluationMap.evaluateOverlay _ _).lift =
      (K.evaluationMap.evaluateOverlay _ _).lift
    rw [LooseEvaluationMap.evaluateOverlay_lift,
      LooseEvaluationMap.evaluateOverlay_lift]
    exact D.availability.lifts h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
      (derivativeMonotoneNextPreparedDemands reads h R' words)
  joins h R' hr words sign j hj := by
    rw [derivativeMonotoneHistory_room, derivativeMonotoneHistory_room]
    exact D.availability.joins h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
      (derivativeMonotoneNextPreparedDemands reads h R' words) sign j hj
  join_collars h R' hr words sign j hj := by
    rw [derivativeMonotoneHistory_room, derivativeMonotoneHistory_room]
    exact D.availability.join_collars h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
      (derivativeMonotoneNextPreparedDemands reads h R' words) sign j hj
  collar_window h R' hr words :=
    ((derivativeMonotonePrepared_controlsLoose K R').collarWindowConstant).symm.le.trans
      (D.availability.collar_window h.baseHistory _ (derivativeMonotoneNextRequest_laterExtension h R' hr)
        (derivativeMonotoneNextPreparedDemands reads h R' words))
  through_anchors R T := by
    let M := K.evaluationMap
    let P := K.restriction
    let base := derivativeMonotoneBaseRequest D K R
    let Q := (D.plan base).working
    obtain ⟨I_C, history, -, -, -, -, -, -, -, hh⟩ := derivativeMonotoneProducedHistories D K R T 0 Fin.elim0
      (fun _ e => e.elim0)
    have hPO' : (M.prepare (derivativeMonotoneRaised D K R)).Refines Q := by
      rw [derivativeMonotoneRaisedPrep_eq]
      exact (D.plan base).refines
    refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := derivativeMonotoneRaised D K R) P M hPO' I_C hcover,
      history, fun q => ⟨?_, ?_, ?_⟩⟩
    · change (derivativeMonotoneRaised D K (history q).request).overlay
        (D.availability.state (history q).baseHistory).request = (derivativeMonotoneSrc K R).overlay Q
      rw [(hh q).1, (hh q).2.1]
      rfl
    · exact PacketTest.weaken_heq (hh q).2.1
        (by
          change (derivativeMonotoneRaised D K (history q).request).overlay
            (D.availability.state (history q).baseHistory).request = (derivativeMonotoneSrc K R).overlay Q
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

theorem derivativeMonotoneSubspaceProduce (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets K.core (derivativeMonotonePlan D K R).working)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (derivativeMonotonePlan D K R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (derivativeMonotoneGrowthBound D K L)) ∧
      ∃ history : ℕ → (derivativeMonotoneAvailability D K reads hcover).History, ∀ q,
        ((derivativeMonotoneAvailability D K reads hcover).state (history q)).request =
          (derivativeMonotonePlan D K R).working ∧
        HEq (((derivativeMonotoneAvailability D K reads hcover).state (history q)).family.test ())
          (I.family.test q) ∧
        (((derivativeMonotoneAvailability D K reads hcover).state (history q)).evaluation ()).lift =
          (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth ((derivativeMonotoneAvailability D K reads hcover).state (history q)).family
            ((derivativeMonotoneAvailability D K reads hcover).state (history q)).evaluation L
            (derivativeMonotoneGrowthBound D K L) := by
  let M := K.evaluationMap
  let P := K.restriction
  let S' := derivativeMonotoneRaised D K R
  let base := derivativeMonotoneBaseRequest D K R
  let Q := (D.plan base).working
  obtain ⟨I_C, history, ⟨profile⟩, hsub, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, hh⟩ :=
    derivativeMonotoneProducedHistories D K R T pd Mc hT
  have hPO' : (M.prepare S').Refines Q := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact (D.plan base).refines
  have hG : PacketLabelGrowth I_C.family I_C.evaluation (M.prepare S')
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R))) := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (hgrowth_C _ (PacketRequest.growthExtension_raiseSideWeight _ _))
  have hprepL : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
      (M.prepare L).GrowthExtension base := by
    intro L hL
    have h := M.prepare_growthExtension L S' (hL.trans (derivativeMonotoneRaised_growthExtension D K R))
    rw [derivativeMonotoneRaisedPrep_eq] at h
    exact h
  have hweak := PacketRequest.overlay_refines_right ((M.refines S').trans hPO')
  refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := S') P M hPO' I_C hcover,
    ordinaryAnchorProfileData_transport I_C
      (IndependentAnchorTests.ofOverlayLooseMap (S := S') P M hPO' I_C hcover) profile rfl rfl
      (fun q _ _ _ hz => (I_C.family.test q).weaken_domain_subset hweak hz) (fun _ => le_rfl) (fun _ => rfl)
      (fun _ => le_rfl) profile.values,
    fun q z hz => hsub q z hz,
    ⟨(M.boundsOfBase ℕ S' Q hPO' I_C.family I_C.evaluation _ B_C hG
      (DerivativeMonotoneHistory.side (history 0) |> fun h => by
        have hr : (history 0).request = R := (hh 0).1
        rw [hr] at h
        exact h)).choose⟩,
    ⟨UniformAnchorGeometry.ofOverlayLooseMap (S := S') P M hPO' G_C hcover⟩,
    hU_C.weaken (PacketRequest.overlay_refines_right ((M.refines S').trans hPO')) rfl,
    fun q i u hu => hrate_C q i u (((I_C.family.test q).commonStart_le_weakenCut hweak).trans_lt hu),
    fun L hL => M.growthOfBase ℕ S' Q hPO' I_C.family I_C.evaluation L _
      (hL.trans (derivativeMonotoneRaised_growthExtension D K R)) (hgrowth_C _ (hprepL L hL)),
    history, fun q => ⟨?_, ?_, ?_, ?_⟩⟩
  · change (derivativeMonotoneRaised D K (history q).request).overlay
      (D.availability.state (history q).baseHistory).request = (derivativeMonotoneSrc K R).overlay Q
    rw [(hh q).1, (hh q).2.1]
    rfl
  · exact PacketTest.weaken_heq (hh q).2.1
      (by
        change (derivativeMonotoneRaised D K (history q).request).overlay
          (D.availability.state (history q).baseHistory).request = (derivativeMonotoneSrc K R).overlay Q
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
      (hL.trans (hr ▸ derivativeMonotoneRaised_growthExtension D K (history q).request))
      ((hh q).2.2.2.2 _ (hprepL L hL))


end Hilbert16.InversePackets.DatumEstimates
