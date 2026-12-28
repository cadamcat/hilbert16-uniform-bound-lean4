import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayBackgroundFit
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesOverlay
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthLaterWordJoin
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.LaterWordJoinSame
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CertifiedBackground
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PreparationKeepsFittedRoomsOfSplit
/-!
# Uniform forward anchors of an overlay availability by growth transport

The overlay availability of a prepared evaluation map over a base availability
(`PacketAvailability.ofPreparedEvaluationMap`) has uniform forward anchor
families at the growth constant `M.growthTransport L (U.growthBound (M.prepare L))`:
the base anchor families, histories and continuation states carry the base
growth of the prepared labels, and the map's growth transport gives the output
growth on the same families.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A growth extension survives replacing its target by a request with the
same numerical and order controls, once the original target refines the new
one. -/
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

/-- Output label growth on the overlay of a source demand, from base growth of
the prepared labels at constant `K`. The source request shares controls with
the original demand, so a growth extension of the demand is one of the source. -/
private theorem overlayTransportGrowth
    {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    {ι : Type} {R O L : PacketRequest m n k b}
    (hPO : (M.prepare (src R)).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (K : ℝ) (hL : L.GrowthExtension R)
    (hbase : PacketLabelGrowth A_base E_base (M.prepare L) K) :
    PacketLabelGrowth
      (A_base.weaken
        (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
      (fun i => M.evaluateOverlay hPO (E_base i))
      L (M.growthTransport L K) := by
  have hsrc : L.GrowthExtension (src R) :=
    PacketRequest.GrowthExtension.of_controlsSame_target hL (src_refines R)
      ((prep_controlsSame R).symm.trans (M.controlsSame (src R)))
  exact M.growthOfBase ι (src R) O hPO A_base E_base L K hsrc hbase

/-- Prepared labels of a growth extension of `R` are a growth extension of the
prepared source request. -/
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

/-- Uniform forward anchor production for the overlay availability of a
prepared evaluation map, with output bounds from the base bounds alone and
output growth from the base growth through `M.growthOfBase`. No growth on arbitrary
evaluations or arbitrary overlay histories is assumed: growth is needed only on
the produced families, their histories and the states reached by `V.next`,
where `U` supplies the base growth.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,245–313,704–794.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def PacketAvailability.ofPreparedEvaluationMap_uniformForwardAnchors_transport_of_fittedRooms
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
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hkept : PreparationKeepsFittedRooms Q (fun R => M.prepare (src R)))
    (hroom : PreparationRoomOnly (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R))) :
    UniformForwardAnchorProduction Q plan_Q
        (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover) := by
  let prep : PacketRequest m n k b → PacketRequest m n k b := fun R => M.prepare (src R)
  exact {
    targets := fun _ => regime_Q.targets_nonempty _
    growthBound := fun L => M.growthTransport L (U.growthBound (M.prepare L))
    growthBound_sameShape :=
      PacketRequest.transport_sameShape M.growthControlInvariant U.growthBound_sameShape
    rateConstant := U.rateConstant
    rateConstant_positive := U.rateConstant_positive
    produce := fun R T => by
      have hw := hworking R
      have hc := hcomparisons R
      revert T
      rw [hw, hc]
      intro T
      let S := src R
      let prepR := M.prepare S
      have hsmall : (S.overlay (plan_C prepR).working).ordinary.smaller ⊆
          (plan_C prepR).working.ordinary.smaller := Set.Subset.rfl
      let T_base := T.ofRestrictionSmaller P hsmall
      obtain ⟨I_C, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, history_C, hh⟩ :=
        U.produce prepR T_base
      have hPO : prepR.Refines (plan_C prepR).working := (plan_C prepR).refines
      let I := I_C.ofOverlayEvaluationMap P M hPO hMcover
      let history : ℕ → OverlayHistory V src prep := fun q =>
        { request := R
          baseHistory := history_C q
          prep_refines := by
            rw [(hh q).1]
            exact hPO
          joins_eq := by
            rw [(hh q).1]
            exact (V.initial_joins prepR).trans (prep_controlsSame R).retainedJoins }
      refine ⟨I,
        boundsOfBase ℕ hPO I_C.family I_C.evaluation B_C,
        ⟨G_C.ofOverlayEvaluationMap P M hPO hMcover⟩,
        hU_C.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hPO)) rfl,
        fun q i u hu => hrate_C q i u (by rw [(I_C.family.test q).geometry_backstep]; exact hu),
        fun L hL => overlayTransportGrowth M src src_refines prep_controlsSame hPO
          I_C.family I_C.evaluation (U.growthBound (M.prepare L)) hL
          (hgrowth_C (M.prepare L) (preparedGrowthExtension_of_src M src src_refines
            prep_controlsSame hL)),
        history, fun q => ⟨?_, ?_, ?_, fun L hL => ?_⟩⟩
      · change S.overlay (V.state (history_C q)).request = S.overlay (plan_C prepR).working
        rw [(hh q).1]
      · exact PacketTest.weaken_heq (hh q).1
          (by
            change S.overlay (V.state (history_C q)).request = S.overlay (plan_C prepR).working
            rw [(hh q).1])
          (hh q).2.1
          ((history q).workingRequest_refines_base (fun R => M.refines (src R)))
          (PacketRequest.overlay_refines_right ((M.refines S).trans hPO))
      · change (M.evaluateOverlay (history q).prep_refines
            ((V.state (history q).baseHistory).evaluation ())).lift =
          (M.evaluateOverlay hPO (I_C.evaluation q)).lift
        rw [M.evaluateOverlay_lift, (hh q).2.2.1, M.evaluateOverlay_lift]
      · exact overlayTransportGrowth M src src_refines prep_controlsSame
          (history q).prep_refines
          (V.state (history q).baseHistory).family
          (V.state (history q).baseHistory).evaluation
          (U.growthBound (M.prepare L)) hL
          ((hh q).2.2.2 (M.prepare L)
            (preparedGrowthExtension_of_src M src src_refines prep_controlsSame hL))
    next_growth := fun h R' hr words L hL => by
      let Q := (V.state h.baseHistory).request
      have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
        LaterRequestExtension.of_controlsSame
          (PacketRequest.overlay_controls (src h.request) Q)
          (prep_controlsSame R').symm hr (h.kept (OverlayTransitions.ofMap M src_transitions) hr)
      have hprep : (M.prepare L).GrowthExtension (prep R') :=
        preparedGrowthExtension_of_src M src src_refines prep_controlsSame hL
      have hjoin : (M.prepare L).GrowthExtension (laterWordRequestJoin Q (prep R')) :=
        hprep.laterWordTarget Q
      have wordsBase := h.step_demandsKept (fun R => M.refines (src R)) prep_controlsSame origins hr words
      have hbase := U.next_growth h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base wordsBase
        (M.prepare L) hjoin
      exact overlayTransportGrowth M src src_refines prep_controlsSame
        (h.step prep_controlsSame (OverlayTransitions.ofMap M src_transitions) R' hr wordsBase).prep_refines
        (V.state (h.step prep_controlsSame (OverlayTransitions.ofMap M src_transitions) R' hr wordsBase).baseHistory).family
        (V.state (h.step prep_controlsSame (OverlayTransitions.ofMap M src_transitions) R' hr wordsBase).baseHistory).evaluation
        (U.growthBound (M.prepare L)) hL
        ((by
            have hstep : (h.step prep_controlsSame (OverlayTransitions.ofMap M src_transitions) R' hr wordsBase).baseHistory =
                V.next h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base wordsBase := rfl
            exact hstep.symm) ▸
          hbase)
    subspace_produce := fun p Mc R T hT => by
      have hw := hworking R
      have hc := hcomparisons R
      revert hT T
      rw [hw, hc]
      intro T hT
      let S := src R
      let prepR := M.prepare S
      have hsmall : (S.overlay (plan_C prepR).working).ordinary.smaller ⊆
          (plan_C prepR).working.ordinary.smaller := Set.Subset.rfl
      let T_base := T.ofRestrictionSmaller P hsmall
      obtain ⟨I_C, ⟨profile⟩, hsubC, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, history_C, hh⟩ :=
        U.subspace_produce p Mc prepR T_base hT
      have hPO : prepR.Refines (plan_C prepR).working := (plan_C prepR).refines
      let I := I_C.ofOverlayEvaluationMap P M hPO hMcover
      let history : ℕ → OverlayHistory V src prep := fun q =>
        { request := R
          baseHistory := history_C q
          prep_refines := by
            rw [(hh q).1]
            exact hPO
          joins_eq := by
            rw [(hh q).1]
            exact (V.initial_joins prepR).trans (prep_controlsSame R).retainedJoins }
      have hProfile : Nonempty (OrdinaryAnchorProfileData I) :=
        ordinaryAnchorProfileData_transport I_C I profile rfl rfl
          (fun q _ _ _ hz => (I_C.family.test q).weaken_domain_subset
            (PacketRequest.overlay_refines_right ((M.refines S).trans hPO)) hz)
          (fun _ => le_rfl) (fun _ => rfl)
          (fun _ => le_rfl) profile.values
      refine ⟨I, hProfile, hsubC,
        boundsOfBase ℕ hPO I_C.family I_C.evaluation B_C,
        ⟨G_C.ofOverlayEvaluationMap P M hPO hMcover⟩,
        hU_C.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hPO)) rfl,
        fun q i u hu => hrate_C q i u (by rw [(I_C.family.test q).geometry_backstep]; exact hu),
        fun L hL => overlayTransportGrowth M src src_refines prep_controlsSame hPO
          I_C.family I_C.evaluation (U.growthBound (M.prepare L)) hL
          (hgrowth_C (M.prepare L) (preparedGrowthExtension_of_src M src src_refines
            prep_controlsSame hL)),
        history, fun q => ⟨?_, ?_, ?_, fun L hL => ?_⟩⟩
      · change S.overlay (V.state (history_C q)).request = S.overlay (plan_C prepR).working
        rw [(hh q).1]
      · exact PacketTest.weaken_heq (hh q).1
          (by
            change S.overlay (V.state (history_C q)).request = S.overlay (plan_C prepR).working
            rw [(hh q).1])
          (hh q).2.1
          ((history q).workingRequest_refines_base (fun R => M.refines (src R)))
          (PacketRequest.overlay_refines_right ((M.refines S).trans hPO))
      · change (M.evaluateOverlay (history q).prep_refines
            ((V.state (history q).baseHistory).evaluation ())).lift =
          (M.evaluateOverlay hPO (I_C.evaluation q)).lift
        rw [M.evaluateOverlay_lift, (hh q).2.2.1, M.evaluateOverlay_lift]
      · exact overlayTransportGrowth M src src_refines prep_controlsSame
          (history q).prep_refines
          (V.state (history q).baseHistory).family
          (V.state (history q).baseHistory).evaluation
          (U.growthBound (M.prepare L)) hL
          ((hh q).2.2.2 (M.prepare L)
            (preparedGrowthExtension_of_src M src src_refines prep_controlsSame hL))
    certified := U.TransportCertificate
      (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      OverlayHistory.baseHistory U.rateConstant
      (fun L => M.growthTransport L (U.growthBound (M.prepare L)))
    certified_background := by
      intro R S certified
      obtain ⟨⟨O, S₀, image, old⟩, _⟩ := certified
      let h := S.history 0
      have oldRequest : (V.state h.baseHistory).request = O := by
        change (V.state (S.history 0).baseHistory).request = O
        rw [image.1 0, S₀.request 0]
      have overlay : h.workingRequest = R := S.request 0
      have refines := h.workingRequest_refines_base (fun R => M.refines (src R))
      have box : h.workingRequest.ordinary.larger ⊆ O.ordinary.larger := by
        rw [← oldRequest]
        exact Set.Subset.rfl
      have transitions : ∀ t ∈ h.workingRequest.transitions, t ∈ O.transitions := by
        rw [← oldRequest]
        exact refines.2.2.2.2.2.2.1
      have uses : ∀ u ∈ h.workingRequest.domainUses, u ∈ O.domainUses := by
        rw [← oldRequest]
        exact refines.2.2.2.1
      rw [← overlay]
      exact backgroundRoomFits_of_atlas P.backgroundAtlas
        (backgroundRoomFits_empty_of_reads (U.certified_background O S₀ old) box transitions uses)
    certified_background_later :=
      OverlayHistory.certifiedBackground_later
        (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
        U U.certified_background_later id (fun _ => rfl)
        P.backgroundAtlas src_refines (fun R => M.refines (src R)) prep_controlsSame
        (OverlayTransitions.ofMap M src_transitions) origins hprep hsrc _
    certified_growth := fun _ _ h => h.2
    forward_families :=
      PacketAvailability.ofPreparedEvaluationMap_forwardFamilies_of_transport_of_fittedRooms V U regime_Q P M
        src src_refines prep_controlsSame src_transitions origins hworking hcomparisons boundsOfBase hMcover hprep hkept hroom hsrc
  }

/-- Uniform forward anchor production for the overlay availability of a
prepared evaluation map, with output bounds from the base bounds alone and
output growth from the base growth through `M.growthOfBase`. No growth on arbitrary
evaluations or arbitrary overlay histories is assumed: growth is needed only on
the produced families, their histories and the states reached by `V.next`,
where `U` supplies the base growth.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,245–313,704–794.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem PacketAvailability.exists_ofPreparedEvaluationMap_uniform_forward_anchors_of_transport_of_fittedRooms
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
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hkept : PreparationKeepsFittedRooms Q (fun R => M.prepare (src R)))
    (hroom : PreparationRoomOnly (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R))) :
    ∃ U' : UniformForwardAnchorProduction Q plan_Q
        (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover),
      ∀ L, U'.growthBound L = M.growthTransport L (U.growthBound (M.prepare L)) := by
  exact ⟨PacketAvailability.ofPreparedEvaluationMap_uniformForwardAnchors_transport_of_fittedRooms
      V U regime_Q P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons
        boundsOfBase hMcover hprep hkept hroom hsrc, fun _ => rfl⟩

/-- The room-split form of the fitted-room anchor production.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem PacketAvailability.exists_ofPreparedEvaluationMap_uniform_forward_anchors_of_transport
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
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hsplit : PreparationRoomSplit (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R))) :
    ∃ U' : UniformForwardAnchorProduction Q plan_Q
        (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover),
      ∀ L, U'.growthBound L = M.growthTransport L (U.growthBound (M.prepare L)) := by
  exact PacketAvailability.exists_ofPreparedEvaluationMap_uniform_forward_anchors_of_transport_of_fittedRooms
    V U regime_Q P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons boundsOfBase hMcover hprep
    (preparationKeepsFittedRooms_of_split Q (fun R => M.prepare (src R)) hsplit) hsplit.roomOnly hsrc

end Hilbert16.Blueprint
