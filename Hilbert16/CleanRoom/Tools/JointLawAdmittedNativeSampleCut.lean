import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawReplyJets
import Hilbert16.CleanRoom.Tools.JointLawResponseGeometryOrder
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleFamily
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # An admitted native sample response at a shorter backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation
open private requestAtPositiveBackstep from Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {N q W : PacketRequest m n k b} {ι : Type}

/-- An admitted native reply uses its own shorter working backstep.
Its temporary tuning and exact native evaluation are available
for interpolation. The visible input still prescribes the seed ray.
Source: 03-separation.tex:91–112,142–172,187–205,1211–1218;
04-calculus.tex:34–77,95–127,223–241,695–713. -/
structure AdmittedNativeSampleCutReply (V : RoomComplexPathSupply C D) (q : PacketRequest m n k b)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  family : ControlledPacketTests F b (D.plan q).working ι
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  accepted : V.evaluations.accepts q ι family evaluation
  room : V.rooms.familyRoom q ι family
  taylor : Nonempty (OrdinaryTaylorControl family (D.plan q).working.taylorOrder)
  covers : family.Covers (D.plan q).comparisons
  guard : RateThreshold m
  numerical : CommonFar A guard
  rates : CommonFar family family.threshold
  comparisons : ∀ e ∈ family.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  free : ∀ i, (family.test i).path.freeLog = (A.test i).path.freeLog
  referenceLog : ∀ i, (family.test i).path.referenceLog = (A.test i).path.referenceLog
  referenceBackground : ∀ i, (family.test i).path.referenceBackground = (A.test i).path.referenceBackground
  temporary : ∀ i, ∃ after : (A.test i).path.start < (family.test i).path.anchor,
    (family.test i).path.anchor ≤ (A.test i).path.anchor ∧
    (A.test i).path.anchor - (family.test i).path.anchor ≤ W.backstep - (D.plan q).working.backstep ∧
    (family.test i).path.uncappedAnchor = ((A.test i).path.retune (family.test i).path.anchor after).uncappedAnchor
  ordinary : ∀ i, (family.test i).ordinary.value = (A.test i).ordinary.value
  reference : ∀ i, (family.test i).ordinary.real_reference = (A.test i).ordinary.real_reference
  start : ∀ i, (A.test i).geometry.commonStart ≤ (family.test i).geometry.commonStart
  inside : ∀ i sign j, ((family.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  angles : ∀ i, (family.test i).geometry.epsilon = (A.test i).geometry.epsilon
  sideWeight : ∀ i, (family.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  sidePower : ∀ i, (family.test i).geometry.sidePower = (A.test i).geometry.sidePower
  defining : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    (family.test i).geometry.sideDefining sign j z = (A.test i).geometry.sideDefining sign j z
  marks : ∀ i sign j, (evaluation i).lift sign j = (seed i).lift sign j
  contours : ∀ i sign j u, (family.test i).geometry.commonStart < u →
    ((family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u ∧
    ((family.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u
  ray : ∀ i u, (A.test i).workingAnchor - W.backstep < u → guard.Ready (A.test i).path u →
    ∀ sign, (u : ℂ) ∈ ((family.test i).geometry.room sign C.firstBand).domain

set_option maxHeartbeats 1300000 in
/-- Use the native control response on the retuned tests at the
original geometric cut. Its native domains and numerical ray
read back to the original visible test without imposing a delay at
the start of that ray.
Source: 03-separation.tex:91–112,142–172,187–205,1211–1218;
04-calculus.tex:34–77,95–127,223–241,695–713. -/
theorem admittedNativeReply_on_shorter_sample_cut (V : RoomComplexPathSupply C D)
    (ready : V.ready N q) (admissions : D.WorkingAdmissions) (shorter : (D.plan q).working.backstep ≤ W.backstep)
    (pay : (D.plan q).working.Refines ((requestAtPositiveBackstep W (D.plan q).working.backstep
      (D.plan q).working.backstep_positive).withItems (D.plan q).working))
    (A : ControlledPacketTests F b W ι) (angular : A.InAngularRooms) (held : D.carrier.Carries A) (forward : FullForwardData D)
    (taylor : OrdinaryTaylorControl A W.taylorOrder) (rates : CommonFar A A.threshold)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) :
    Nonempty (AdmittedNativeSampleCutReply V q A seed) := by
  let native := (D.plan q).working
  obtain ⟨B, E, Bangular, thresholds, read, Btaylor⟩ :=
    controlledFamily_retuneForShorterBackstep A rates.clockFree angular seed
      native.backstep native.backstep_positive shorter
  let wide := B.withItems native
  let seeds : ∀ i, PacketFlagEvaluation C (wide.test i) := fun i => { E i with }
  -- the retuned family lies on the same free logarithms, references and side powers
  have heldB : D.carrier.Carries B := {
    tuned := fun i => by
      obtain ⟨⟨after, retuned, -⟩, -, -, -, -, -, working, -⟩ := read i
      rw [retuned]
      refine ((held.tuned i).retune _ after).mono (le_of_eq ?_)
      rw [working]
      change _ = _ - (W.backstep - native.backstep) - native.backstep
      ring
    side_power := fun i => (read i).1.choose_spec.2.2.2.2.2.1.trans_le (held.side_power i)
    references := fun i t past => by
      obtain ⟨after, retuned, _⟩ := (read i).1
      have before : (A.test i).workingAnchor - W.backstep < t := by
        have moved := (read i).2.2.2.2.2.2.1
        change (B.test i).workingAnchor - native.backstep < t at past
        rw [moved] at past
        linarith
      have background : (B.test i).path.referenceBackground = (A.test i).path.referenceBackground := by
        rw [retuned]
        rfl
      rw [(read i).2.1, (read i).2.2.2.1, background]
      exact held.references i t before
    taylor := Btaylor W.taylorOrder taylor }
  have heldWide : D.carrier.Carries wide := ⟨heldB.tuned, heldB.side_power, heldB.references, heldB.taylor⟩
  let input := fullRoomWeakenFamily wide pay wide.commonBound le_rfl
  let flags := fun i => weakenFlag (seeds i) pay
  have numericalNames : CommonFar input input.threshold := by
    intro e used
    exact rates e (thresholds ▸ used)
  have compared := forward.covers q input
  have admission := admissions q input
    (ControlledPacketTests.InAngularRooms.of_refines pay (fun _ => rfl) Bangular)
    (CarriedFamily.weaken heldWide pay fun _ => rfl)
  have offered := V.rooms.selected_angular q ι input admission flags
  obtain ⟨O, admitted, room, nativeTaylor, ordinaryTest, anchors, _, _, keeps⟩ :=
    V.controlled_response N q ready ι input flags compared offered
      (ordinaryTaylor_on_fullRoomWeaken wide pay (Btaylor W.taylorOrder taylor).some)
  have inputCut (i : ι) : (input.test i).workingAnchor - native.backstep =
      (A.test i).workingAnchor - W.backstep := by
    change (B.test i).workingAnchor - native.backstep = _
    rw [(read i).2.2.2.2.2.2.1]
    ring
  have liftedStart (i : ι) :
      (A.test i).geometry.commonStart ≤ (O.family.test i).geometry.commonStart := by
    rw [(A.test i).geometry_backstep, (O.family.test i).geometry_backstep, ← inputCut i]
    exact sub_le_sub_right (anchors i) _
  have inputStart (i : ι) : (input.test i).geometry.commonStart = (A.test i).geometry.commonStart := by
    rw [(input.test i).geometry_backstep, (A.test i).geometry_backstep]
    exact inputCut i
  have referenceLog (i : ι) : (O.family.test i).path.referenceLog = (A.test i).path.referenceLog :=
    ((O.same_inputs i).2.1).symm.trans (read i).2.2.1
  have numerical : CommonFar A O.threshold := by
    intro e used
    obtain ⟨t, paid, equal⟩ := O.threshold_expressions e used
    rw [equal]
    exact numericalNames t paid
  refine ⟨{
    family := O.family
    evaluation := O.evaluation
    bounds := O.bounds
    accepted := admitted
    room := room
    taylor := nativeTaylor
    covers := ?_
    guard := O.threshold
    numerical := numerical
    rates := ?_
    comparisons := ?_
    free := fun i => ((O.same_inputs i).1).symm.trans (read i).2.1
    referenceLog := referenceLog
    referenceBackground := ?_
    temporary := ?_
    ordinary := fun i => ((O.same_inputs i).2.2.2.2.2).symm.trans (congrArg OrdinaryTest.value (read i).2.2.2.1)
    reference := ?_
    start := liftedStart
    inside := ?_
    angles := fun i => (funext fun j => keeps.1 i j).trans (read i).1.choose_spec.2.2.2.1
    sideWeight := fun i => (O.side_weight i).trans (read i).1.choose_spec.2.2.2.2.1
    sidePower := fun i => (O.side_power i).trans (read i).1.choose_spec.2.2.2.2.2.1
    defining := fun i sign j z present => (O.side_defining i sign j z present).trans
      (congrFun (congrFun (congrFun (read i).1.choose_spec.2.2.2.2.2.2 sign) j) z)
    marks := ?_
    contours := ?_
    ray := ?_ }⟩
  · intro e used
    obtain ⟨d, paid, equal⟩ := compared e used
    obtain ⟨t, ht, same⟩ := O.retained_threshold_expressions d paid
    exact ⟨t, ht, equal.trans same⟩
  · intro e used
    obtain ⟨t, paid, equal⟩ := O.family_threshold_expressions e used
    rw [equal]
    exact numericalNames t paid
  · intro e used
    obtain ⟨t, paid, equal⟩ := O.family_threshold_expressions e used
    exact ⟨t, thresholds ▸ paid, equal⟩
  · intro i
    obtain ⟨after, retuned, _⟩ := (read i).1
    have readBackground : (B.test i).path.referenceBackground = (A.test i).path.referenceBackground := by
      rw [retuned]
      rfl
    exact ((O.same_inputs i).2.2.1).symm.trans readBackground
  · intro i
    obtain ⟨after, retuned, earlier, bounded, _⟩ := (read i).1
    have anchor : (O.family.test i).path.anchor = (B.test i).path.anchor := (O.same_inputs i).2.2.2.2.1.symm
    have kept : (O.family.test i).path.uncappedAnchor = (B.test i).path.uncappedAnchor := (O.same_inputs i).2.2.2.1.symm
    refine ⟨anchor.symm ▸ after, anchor.trans_le earlier, ?_, kept.trans ?_⟩
    · rw [anchor]
      exact bounded
    · change (B.test i).path.uncappedAnchor = fun j =>
        ((A.test i).path.uncappedAnchor j).map (fun c =>
          c * Real.exp ((O.family.test i).path.anchor - (A.test i).path.anchor))
      rw [anchor]
      exact congrArg FreePath.uncappedAnchor retuned
  · intro i
    exact (congrArg OrdinaryTest.real_reference (ordinaryTest i)).trans
      (congrArg OrdinaryTest.real_reference (read i).2.2.2.1)
  · intro i sign j z hz
    have original := (read i).2.2.2.2.2.2.2.2 sign j
    exact original.1 ((wide.test i).weaken_domain_subset pay (O.domain_subset i sign j hz))
  · intro i sign j
    exact (O.lifts i sign j).trans (congrFun (congrFun (read i).2.2.2.2.2.1 sign) j)
  · intro i sign j u after
    have responsePast : ((O.family.test i).geometry.room sign j).start < u :=
      ((O.family.test i).geometry.common_start sign j).trans_lt after
    have sourcePast : ((input.test i).geometry.room sign j).start < u :=
      (((input.test i).geometry.common_start sign j).trans (inputStart i)).trans_lt
        ((liftedStart i).trans_lt after)
    have good := keeps.2 i sign j u responsePast sourcePast
    have side := O.side_eq i sign j u responsePast sourcePast
    have original := (read i).2.2.2.2.2.2.2.2 sign j
    exact ⟨good.trans (congrFun original.2.1 u), side.trans (congrFun original.2.2 u)⟩
  · intro i u after readyH sign
    have same := O.threshold.ready_iff_of_clockFree numerical.clockFree
      ((read i).2.2.1).symm u
    exact O.full_forward_ray i u ((inputCut i).symm ▸ after) (same.mp readyH) sign

#print axioms admittedNativeReply_on_shorter_sample_cut

end Hilbert16.CleanRoom.JointGrowth
