import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawRetainedInventoryAvailability
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
/-! # The whole joint response in a fitted ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint
open private originalIndex from Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C} {R W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι} {O : OrdinaryRoom n b}

set_option maxHeartbeats 1500000 in
private def frameOnOrdinaryRoom
    {E : ∀ e i, PacketEvaluation (Y e).core (A.test i)}
    (range : PacketFamilyOrdinaryRange A O) (J : FrameEstimates A v Y E (fun _ _ _ _ => True)) :
    FrameEstimates (packetFamilyOnOrdinaryRoom A O range) v Y
      (fun e i => evaluationOnOrdinaryRoom A O range i (E e i)) (fun _ _ _ _ => True) where
  evaluation := fun e i => evaluationOnOrdinaryRoom A O range i (J.evaluation e i)
  same_lifts := J.same_lifts
  good_evaluation := J.good_evaluation
  growthBound := fun e _ => (J.bounds e).constant
  growth := fun e _ fit => PacketLabelGrowth.of_uniformBounds
    (uniformBoundsOnOrdinaryRoom range (J.bounds e).toUniformPacketBounds) fit
  bounds := fun e => boundsOnOrdinaryRoom range (J.bounds e)
  commonThreshold := J.commonThreshold
  common_threshold_expressions := J.common_threshold_expressions
  common_comparisons_diverge := J.common_comparisons_diverge
  bounds_ready := J.bounds_ready
  crossJoinWeight := J.crossJoinWeight
  crossJoinWeight_nonnegative := J.crossJoinWeight_nonnegative
  cross_loss := by
    intro e e' ε positive
    obtain ⟨K, H, names, produce⟩ := J.cross_loss e e' ε positive
    refine ⟨K, H, names, fun K' H' hc ready => ?_⟩
    obtain ⟨nonnegative, loss⟩ := produce K' H' hc ready
    exact ⟨nonnegative, fun h h' src =>
      loss h h' (originalIndex range W.retainedJoins W (fun i => (A.test i).join_epsilon_guard) src)⟩
  cross_join_room := fun e e' src j held =>
    J.cross_join_room e e' (originalIndex range W.retainedJoins W (fun i => (A.test i).join_epsilon_guard) src) j held
  common_join_room := by
    obtain ⟨w, nonnegative, dominates, room⟩ := J.common_join_room
    exact ⟨w, nonnegative, dominates, fun e src j held =>
      room e (originalIndex range W.retainedJoins W (fun i => (A.test i).join_epsilon_guard) src) j held⟩
  common_safe_columns := fun i a start ready => by
    obtain ⟨u, interval, safe⟩ := J.common_safe_columns i a start ready
    refine ⟨u, interval, fun e => ?_⟩
    exact ⟨(safe e).growth, (safe e).entering, (safe e).background_growth, (safe e).background_entering⟩

private theorem room_bounds_heq {K : PacketCore Tag F n b} {T U : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation K (T.test i)} {G : ∀ i, PacketEvaluation K (U.test i)}
    {B : DifferentiatedPacketBounds T E} {B' : DifferentiatedPacketBounds U G}
    (before : PacketFamilyOrdinaryRange T O) (after : PacketFamilyOrdinaryRange U O)
    (family : T = U) (evaluation : HEq E G) (bounds : HEq B B') :
    packetFamilyOnOrdinaryRoom T O before = packetFamilyOnOrdinaryRoom U O after ∧
      HEq (fun i => evaluationOnOrdinaryRoom T O before i (E i))
        (fun i => evaluationOnOrdinaryRoom U O after i (G i)) ∧
      HEq (boundsOnOrdinaryRoom before B) (boundsOnOrdinaryRoom after B') := by
  subst U
  obtain rfl := eq_of_heq evaluation
  obtain rfl := eq_of_heq bounds
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

set_option maxHeartbeats 2000000 in
/-- Reading different ordinary-box guards preserves the full joint
response on the same paths, including both source loss thresholds and
every ordered cross loss. The datum's growth constants depend on the
finite shape, so the new box does not change the estimate read here.
Source: 03-separation.tex:91–112,142–172,187–205;
04-calculus.tex:34–77,95–127,223–241,407–429. -/
theorem JointResponse.onOrdinaryRoom
    {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)} {far : RateThreshold m}
    {G : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (range : PacketFamilyOrdinaryRange A O) (reply : JointResponse A Y seed far R G)
    (chosen : Fin v) :
    JointResponse (packetFamilyOnOrdinaryRoom A O range) Y
      (fun e i => flagOnOrdinaryRoom A O range i (seed e i)) far R G := by
  obtain ⟨T, E, J, answers, exactAnswers, ready, losses, growth⟩ := reply
  have finalRange : PacketFamilyOrdinaryRange T O :=
    (exactAnswers chosen).1 ▸ range.on_response (answers chosen)
  let frame := frameOnOrdinaryRoom finalRange J
  refine ⟨packetFamilyOnOrdinaryRoom T O finalRange,
    (fun e i => evaluationOnOrdinaryRoom T O finalRange i (E e i)), frame,
    (fun e => responseOnOrdinaryRoom range (answers e)), ?_, ready, ?_, ?_⟩
  · intro e
    obtain ⟨family, evaluation, bounds, targets, source⟩ := exactAnswers e
    have receipts := responseOnOrdinaryRoom_forward range (answers e) targets source
    obtain ⟨room, eval, bd⟩ := room_bounds_heq (B := (answers e).bounds) (B' := J.bounds e)
      (range.on_response (answers e)) finalRange family evaluation bounds
    exact ⟨room, eval, bd, receipts.1, receipts.2⟩
  · intro ε positive
    obtain ⟨K, H, nonnegative, far, pairs⟩ := losses ε positive
    exact ⟨K, H, nonnegative, far, fun e e' src =>
      pairs e e' (originalIndex finalRange W.retainedJoins W (fun i => (T.test i).join_epsilon_guard) src)⟩
  · intro e L fit
    obtain ⟨labels, _, words, uses, _, _, transitions, _⟩ := fit
    let P := InversePackets.DatumEstimates.DerivativeMonotoneForward.withGrowthShape (R.frameOverlay W) L
    have fits : P.GrowthExtension (R.frameOverlay W) :=
      InversePackets.DatumEstimates.DerivativeMonotoneForward.withGrowthShape_growthExtension
        labels uses transitions words
    have same : P.SameGrowthShape L :=
      InversePackets.DatumEstimates.DerivativeMonotoneForward.withGrowthShape_same _ L
    exact labelGrowthOnOrdinaryRoom finalRange
      (PacketLabelGrowth.of_sameShape same.symm ((shape e P L same) ▸ growth e P fits.refines))

#print axioms JointResponse.onOrdinaryRoom

end Hilbert16.CleanRoom.JointGrowth
