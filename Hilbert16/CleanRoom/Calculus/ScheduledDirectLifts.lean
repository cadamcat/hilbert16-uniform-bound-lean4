import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectReceipts
import Hilbert16.CleanRoom.Calculus.ScheduledDirectState
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledServedLift
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawFrameLifts
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The two kinds of marked samples on the native scalar

A thin family is interpolated at the earlier reference of the
output plan. A family already recorded at the marks uses a
restriction of its own admitted tests and histories.
Source: `03-separation.tex:91–147,191–205,1211–1287`,
`04-calculus.tex:34–77,199–241,663–817,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}
  (B : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)
  (move : B.Rebases advance) (order : ℕ) (coherence : PacketCoherence C order B.firstPlan)

local notation "D" => B.datum advance move order coherence
private abbrev working (R : PacketRequest m n k b) := (B.firstPlan R).working
local notation "W" => working B

def rooms : SupplyRooms C D := SupplyRooms.ofAdmissions _ (fun _ _ _ admitted => admitted)

def accepts : DatumEvaluationRooms C D where
  accepts R _ A E := SlackThinRooms B.service.depth A ∨ MarkedHistories (data := D) V.mark R A E

local notation "U" => B.rooms advance move order coherence
local notation "Y" => B.accepts advance move order coherence

theorem admittedRestriction {Q R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {credit : ℝ} (pos : 0 ≤ credit)
    (paid : R.Refines Q) (back : R.backstep + credit ≤ Q.backstep)
    (angular : A.InAngularRooms) (held : V.carrier.Carries A) :
    FamilyAdmittedAt V.carrier (fullRoomWeakenFamily A paid A.commonBound le_rfl) credit := by
  let L := R.familyAdmission credit pos
  have fit : L.Refines Q := by
    obtain ⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, _, rest⟩ := paid
    exact ⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, back, rest⟩
  let earlier := fullRoomWeakenFamily A fit A.commonBound le_rfl
  have earlierRoom : earlier.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have earlierCarried : V.carrier.Carries earlier := CarriedFamily.weaken held fit fun _ => rfl
  exact ⟨ControlledPacketTests.InAngularRooms.of_refines paid (fun _ => rfl) angular,
    CarriedFamily.weaken held paid fun _ => rfl,
    pos, ⟨⟨earlier, ⟨earlierRoom, earlierCarried⟩, fun _ => rfl⟩⟩⟩

set_option maxHeartbeats 3200000 in
theorem lifts (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) :
    ∃ jets₂ : ℕ, ∀ (R : PacketRequest m n k b) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near B.service.depth jets₁ (P.admission (B.first R)) →
      ∃ (side back : ℝ), (P.admission (B.first R)).backstep ≤ back ∧
        ∀ (Q : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b (W Q) ι)
          (E : ∀ i, PacketEvaluation C (A.test i)),
        PaysFiniteRequest (W R) (W Q) → (W Q).retainedJoins = (W R).retainedJoins →
        max jets₂ (2 * jets₁ + 2) ≤ (W Q).jetOrder →
        max jets₂ (2 * jets₁ + 2) ≤ (W Q).taylorOrder →
        side ≤ (W Q).minimumSideWeight → (∀ j, 2 * (W Q).maximumJoinEpsilon j ≤ (W R).maximumJoinEpsilon j) →
        back < (W Q).backstep → 12 ≤ (W Q).taylorOrder → order + 2 ≤ (W Q).taylorOrder →
        (Y).accepts Q ι A E → (U).familyRoom Q ι A →
        ∀ atoms : List (PacketAtom C), order ≤ (W R).jetOrder → ∀ μ : VanishingModulus,
          ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∀ points : ι → ℂ, SamplePoints (data := D) R A E atoms μ H points →
              MarkedLift V.mark (U) (Y) R A E atoms points K := by
  obtain ⟨jets, ready⟩ := exists_scheduledLiftWithAt B.service (depth := B.service.depth) B.regime P
  refine ⟨jets, fun R {_} serves => ?_⟩
  obtain ⟨side, back, large, lift⟩ := ready (B.first R) serves (B.within R) (B.ten R)
  refine ⟨side, back, large, ?_⟩
  intro Q ι A E paid joins jet taylor weight angles later twelve coh accepted room atoms orderFit μ
  have admission := (U).family_of Q ι A room
  have angular : A.InAngularRooms := admission.1
  have carried : V.carrier.Carries A := admission.2.1
  rcases accepted with thin | recorded
  · have explicit (i : ι) : ExplicitPath (A.test i).path ((A.test i).workingAnchor - (W Q).backstep) :=
      (V.carrier_carries.mp carried).tuned i
    obtain ⟨K, H, names, samples⟩ := lift A jet taylor weight angles later twelve
      (V.carrier_carries.mp carried) explicit angular thin μ
    refine OwnAnswers.markedLift_of_tracked (near := near) (growth := growth)
      (U) (Y) atMarks main backgrounds (fun _ _ _ _ held => Or.inr held)
      R Q A E coh angular carried atoms orderFit μ (fun _ held => (List.not_mem_nil held).elim)
      (B.supply advance) (B.carried advance move order coherence) (B.states advance).availability_growth
      ?_ K H names samples
    intro T G bounds tracked
    exact ⟨fun i => (⟨B.first R, T.reindex (fun _ => i), fun _ => G i, bounds.reindex (fun _ => i),
      tracked.reindex (fun _ => i)⟩ : DirectWindowState near P), fun _ => ⟨rfl, HEq.rfl, rfl⟩⟩
  · have before := admittedRestriction (V := V) (B.reserve_nonnegative R) paid.refines
      (large.trans later.le) angular carried
    obtain ⟨K, read⟩ := recorded.marked_lifts_of_admission (U) (Y) (fun _ _ held => Or.inr held)
      paid before joins (fun _ held => (List.not_mem_nil held).elim) orderFit atoms
    exact ⟨K, A.threshold, fun e held => ⟨e, held, rfl⟩, fun points sample =>
      read points sample.anchor sample.ready sample.inside⟩

#print axioms admittedRestriction
#print axioms lifts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan
