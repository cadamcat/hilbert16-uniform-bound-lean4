import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawExactPlanJoins
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.RequestRooms.AngularRooms
/-! # Packet data over the chart of a frame

Two scalars of one frame have the same real scales and backgrounds at their common real points. So the chart of one of
them, over its ordinary domain, is a chart of the other. The plans of a scalar reply on the families which
the chart carries in the angular rooms, and these are the families of its packet data.
Source: `02-flags.tex:33–71,597–617,659–697`; `03-separation.tex:91–112,132–205`;
`04-calculus.tex:36–77,95–127,223–241,280–313,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology
open private representative_value from Hilbert16.CleanRoom.Tools.JointLawFrameTransfer

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C Out : PacketCore Tag F n b}

/-- Two scalars of a frame have the same real scales at common points. -/
theorem SameFrame.realScale (same : SameFrame C Out) {x : Space (n + k)} (first : x ∈ C.realDomain)
    (second : x ∈ Out.realDomain) : Out.realScaleFunction x = C.realScaleFunction x := by
  funext i
  have value := representative_value (f := C.logarithm true C.firstBand i) (g := Out.logarithm true Out.firstBand i)
    (by rw [same.logarithm, same.firstBand]) (congrFun same.lift x) (C.realLogarithm x first i)
    (Out.realLogarithm x second i)
  rw [C.realScale_identity x first i, Out.realScale_identity x second i, value]

/-- Two scalars of a frame have the same real backgrounds at common points. -/
theorem SameFrame.realBackground (same : SameFrame C Out) {x : Space (n + k)} (first : x ∈ C.realDomain)
    (second : x ∈ Out.realDomain) : Out.realBackgroundFunction x = C.realBackgroundFunction x := by
  funext i
  have value := representative_value (f := C.background true C.firstBand i) (g := Out.background true Out.firstBand i)
    (by rw [same.background, same.firstBand]) (congrFun same.lift x) (C.realBackground x first i)
    (Out.realBackground x second i)
  rw [C.realBackground_identity x first i, Out.realBackground_identity x second i] at value
  exact Complex.ofReal_injective value

/-- The chart of one scalar of a frame, at the points over its ordinary domain, is a chart of every other scalar of
the frame. Source: `02-flags.tex:33–71,597–617,659–697`; `04-calculus.tex:36–57,223–241,280–313`. -/
def _root_.Hilbert16.Blueprint.FamilyCarrier.onFrame (V : FamilyCarrier C) (same : SameFrame C Out) :
    FamilyCarrier Out where
  room := V.room ∩ {x | (fun j : Fin n => x (Fin.castAdd k j)) ∈ C.ordinaryDomain}
  background := V.background
  agrees x here common :=
    (V.agrees x (same.symm.inside here common.2) common.1).trans (same.realBackground (same.symm.inside here common.2) here).symm
  reached x S admissible converges saturated scales backgrounds := by
    have near := converges.eventually (C.ordinaryDomain_open.mem_nhds C.ordinary_contains)
    obtain ⟨N, late⟩ := eventually_atTop.mp near
    have member (q : ℕ) : x (q + N) ∈ C.realDomain :=
      same.symm.inside (admissible _) (late (q + N) (Nat.le_add_left _ _))
    have shift : StrictMono fun q : ℕ => q + N := fun _ _ lt => Nat.add_lt_add_right lt N
    have tail := V.reached (fun q => x (q + N)) (S.reindex (fun q => q + N) shift) member
      (converges.comp (tendsto_add_atTop_nat N)) (saturated.reindex (fun q => q + N) shift)
      (fun q => (scales (q + N)).trans (same.realScale (member q) (admissible _)))
      (fun q => (backgrounds (q + N)).trans (same.realBackground (member q) (admissible _)))
    obtain ⟨M, far⟩ := eventually_atTop.mp tail
    refine eventually_atTop.mpr ⟨M + N, fun q hq => ⟨?_, late q (by omega)⟩⟩
    have here := far (q - N) (by omega)
    rwa [Nat.sub_add_cancel (by omega : N ≤ q)] at here
  sidePower := V.sidePower
  side_room := V.side_room

/-- A family whose ordinary room lies over the ordinary domain of the first scalar is carried by the chart of one of
the scalars exactly when the other one carries it.
Source: `02-flags.tex:659–697`; `04-calculus.tex:46–77,223–241,663–694`. -/
theorem _root_.Hilbert16.Blueprint.FamilyCarrier.onFrame_carries (V : FamilyCarrier C) (same : SameFrame C Out)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (box : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ W.ordinary.larger → t ∈ C.ordinaryDomain) :
    (V.onFrame same).Carries A ↔ V.Carries A := by
  refine ⟨fun h => ⟨h.tuned, h.side_power, fun i t past => ⟨(h.references i t past).1.1, (h.references i t past).2⟩,
    h.taylor⟩, fun h => ⟨h.tuned, h.side_power, fun i t past => ⟨⟨(h.references i t past).1, ?_⟩,
      (h.references i t past).2⟩, h.taylor⟩⟩
  have inside := ((A.test i).room_ordinary_range
    ((A.test i).root_ray_of_cut_lt C.firstBand C.firstBand_zero true past)).2
  rw [A.reference_eq_value i past] at inside
  have ordinary := box _ inside
  change (fun j : Fin n => Fin.append ((A.test i).ordinary.real_reference t) _ (Fin.castAdd k j)) ∈ C.ordinaryDomain
  simpa only [Fin.append_left] using ordinary

/-- The plans of a scalar reply on every family in the angular rooms which the chart carries: with their truncations,
with the growth of each part of the working request, with ready targets and paid source losses.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241`. -/
def CarriedWorkingReplies (chart : FamilyCarrier C) (plan : ∀ R, PlannedPacketRequest Out R)
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (plan R).working ι),
    A.InAngularRooms → chart.Carries A → ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧ O.KeepsJoins ∧
        (∀ L, L.Refines (plan R).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O

set_option maxHeartbeats 2500000 in
/-- The replies hold in the smaller ordinary room of the plan of the context's anchors.
Source: `03-separation.tex:91–112,142–172,187–205`; `04-calculus.tex:34–77,95–127,223–241`. -/
theorem CarriedWorkingReplies.onNativeRooms {chart : FamilyCarrier C} (Ctx : PacketData C)
    {plan : ∀ R, PlannedPacketRequest Out R} {growth : PacketRequest m n k b → ℝ}
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q) (reply : CarriedWorkingReplies chart plan growth) :
    CarriedWorkingReplies chart (fun R => planOnNativeAnchorRoom (plan R) Ctx) growth := by
  intro R ι A angular carried seed
  let P := plan R
  let O := (planOnNativeAnchorRoom P Ctx).working.ordinary
  have fits := (planOnNativeAnchorRoom_controls P Ctx).1
  let range : PacketFamilyOrdinaryRange A P.working.ordinary :=
    PacketFamilyOrdinaryRange.of_box_subset A P.working.ordinary fits.2.2.2.2.2.2.2.2.2.2.2.2.1
  let B : ControlledPacketTests F b P.working ι :=
    packetFamilyOnOrdinaryRoomWithJoins A P.working.ordinary P.working.retainedJoins range
  let flags : ∀ i, PacketFlagEvaluation Out (B.test i) := fun i =>
    flagOnOrdinaryRoomWithJoins A P.working.ordinary P.working.retainedJoins range i (seed i)
  have held : chart.Carries B := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨answer, cuts, keeps, grows, ⟨H, far, targets, losses⟩⟩ := reply R ι B angular held flags
  let fitRange : PacketFamilyOrdinaryRange B O := familyOwnRoomRange A
  let transported : FlagPacketResponse A seed := responseOnOrdinaryRoomWithJoins fitRange P.working.retainedJoins
    (fun _ h => h) answer
  refine ⟨transported, cuts, ⟨fun i j => keeps.1 i j, fun i sign j u hf hA => keeps.2 i sign j u hf hA⟩, ?_, H, far,
    responseOnOrdinaryRoomWithJoins_forward fitRange P.working.retainedJoins (fun _ h => h) answer targets losses⟩
  intro L held
  let original := L.withRoom P.working.ordinary
  have supported : original.Refines P.working := held.onOrdinaryRoom P.working.ordinary
  have same : original.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have measured := PacketLabelGrowth.of_sameShape same.symm ((shape original L same) ▸ grows original supported)
  exact labelGrowthOnOrdinaryRoomWithJoins (fitRange.on_response answer) P.working.retainedJoins measured

/-- The replies of the plans at the demands of the caller. -/
def CarriedPlannedReplies (chart : FamilyCarrier C) (plan : ∀ R, PlannedPacketRequest C R)
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (plan R).working ι),
    A.InAngularRooms ∧ chart.Carries A → ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i),
      ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧ O.KeepsJoins ∧
        (∀ L, L.GrowthExtension R → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O

/-- The replies of the plans at the demands of the caller which grow at every request below the working request of the
plan. Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:95–109,141–158,288–304`. -/
def CarriedForwardReplies (chart : FamilyCarrier C) (plan : ∀ R, PlannedPacketRequest C R)
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (plan R).working ι),
    A.InAngularRooms ∧ chart.Carries A → ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i),
      ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧ O.KeepsJoins ∧
        (∀ L, L.Refines (plan R).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O

/-- Replies which grow below the working request grow at the growth extensions of the request. -/
theorem CarriedForwardReplies.planned {chart : FamilyCarrier C} {plan : ∀ R, PlannedPacketRequest C R}
    {growth : PacketRequest m n k b → ℝ} (reply : CarriedForwardReplies chart plan growth) :
    CarriedPlannedReplies chart plan growth := by
  intro R ι A held seed
  obtain ⟨O, cuts, keeps, grows, forward⟩ := reply R ι A held seed
  exact ⟨O, cuts, keeps, fun L ext => grows L (ext.refines.trans (plan R).refines), forward⟩

/-- Replies at the working requests of the plans are replies at the demands of the caller. -/
theorem CarriedWorkingReplies.planned {chart : FamilyCarrier C} (same : SameFrame C Out)
    {plan : ∀ R, PlannedPacketRequest Out R} {growth : PacketRequest m n k b → ℝ}
    (box : ∀ R (t : Space n), (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ C.ordinaryDomain)
    (reply : CarriedWorkingReplies chart plan growth) : CarriedPlannedReplies (chart.onFrame same) plan growth := by
  intro R ι A held seed
  obtain ⟨O, cuts, keeps, grows, forward⟩ := reply R ι A held.1 ((chart.onFrame_carries same A (box R)).mp held.2) seed
  exact ⟨O, cuts, keeps, fun L ext => grows L (ext.refines.trans (plan R).refines), forward⟩

/-- Packet data on selected plans, histories and responses, for the families which a chart carries in the angular rooms.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:46–77,95–127,223–241,663–694`. -/
def packetDatumOnCarriedHistories (chart : FamilyCarrier C) (regime : PacketRegimeWitness C)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (ordinary : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ C.ordinaryDomain)
    (order : ℕ) (coherence : PacketCoherence C order plan) (V : PacketAvailability C plan)
    (U : UniformForwardAnchorProduction C plan V) (growth : PacketRequest m n k b → ℝ)
    (fixedGrowth : U.growthBound = growth) (replies : CarriedPlannedReplies chart plan growth) : PacketData C where
  regime := regime
  plan := plan
  coherenceOrder := order
  coherence := coherence
  availability := V
  uniform_forward_anchors := U
  ordinary_room := ordinary
  independent_tests := fun R targets => by
    obtain ⟨I, _⟩ := V.through_anchors R targets
    exact ⟨I⟩
  carrier := chart
  familyRooms := fun _ _ A => A.InAngularRooms ∧ chart.Carries A
  planned_response := fun R ι A _ rooms seed => (replies R ι A rooms seed).choose
  planned_transition := fun R ι A _ rooms seed => (replies R ι A rooms seed).choose_spec.1.1
  planned_background := fun R ι A _ rooms seed => (replies R ι A rooms seed).choose_spec.1.2
  planned_growth := fun R ι A _ rooms seed L extension => by
    rw [fixedGrowth]
    exact (replies R ι A rooms seed).choose_spec.2.2.1 L extension
  familyRooms_angular := fun _ _ A admission _ => (familyAdmittedAt_zero chart A).mp admission

/-- The responses and histories of the data give its full forward data.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:46–77,110–122,228–231`. -/
theorem packetDatumOnCarriedHistories_forward (chart : FamilyCarrier C) (regime : PacketRegimeWitness C)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (ordinary : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ C.ordinaryDomain)
    (order : ℕ) (coherence : PacketCoherence C order plan) (V : PacketAvailability C plan)
    (U : UniformForwardAnchorProduction C plan V) (growth : PacketRequest m n k b → ℝ)
    (fixedGrowth : U.growthBound = growth) (replies : CarriedPlannedReplies chart plan growth)
    (available : AvailabilityLabelGrowth V growth) (rate : ∀ R, PlanRateGap (plan R).toQuantitativePacketPlan) :
    let out := packetDatumOnCarriedHistories chart regime plan ordinary order coherence V U growth fixedGrowth replies
    AvailabilityLabelGrowth out.availability out.uniform_forward_anchors.growthBound ∧ FullForwardData out := by
  intro out
  constructor
  · change AvailabilityLabelGrowth V U.growthBound
    rw [fixedGrowth]
    exact available
  · exact ⟨rate, fun R ι A _ rooms seed _ _ => (replies R ι A rooms seed).choose_spec.2.2.2⟩

#print axioms CarriedForwardReplies.planned
#print axioms Hilbert16.Blueprint.FamilyCarrier.onFrame
#print axioms Hilbert16.Blueprint.FamilyCarrier.onFrame_carries
#print axioms CarriedWorkingReplies.onNativeRooms
#print axioms packetDatumOnCarriedHistories
#print axioms packetDatumOnCarriedHistories_forward

end Hilbert16.CleanRoom.JointGrowth
