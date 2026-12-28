import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplySampleHistory
import Hilbert16.CleanRoom.Tools.JointLawRetainedContinuation
import Hilbert16.CleanRoom.Tools.JointLawSampleOnExistingHistory
import Hilbert16.CleanRoom.Tools.JointLawWeakenedHistorySupply
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Families with carried histories at the marks lift by themselves

An evaluated family at the marks of its free paths, whose members are states of a supply with carried histories, is
lifted at a weaker ready request by itself: the weakened tests are states of the supply with the weakened histories,
which is carried again, and the weakened family is again of this kind.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:34–77,223–241,695–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C} {ι : Type}

/-- The supply with the weakened histories of its states. -/
abbrev weakenedSupply (supply : PacketPathSupply C data) : PacketPathSupply C data :=
  supply.withContinuedStates (fun state => ∃ h : WeakenedPacketHistory supply, h.state = state)
    (WeakenedPacketHistory.statesContinue (V := supply))

theorem weakenedSupply_growth (supply : PacketPathSupply C data)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound) :
    AvailabilityLabelGrowth (weakenedSupply supply) data.uniform_forward_anchors.growthBound := by
  apply PacketAvailability.withContinuedStates_growth supply (WeakenedPacketHistory.statesContinue (V := supply)) growth
  intro state member U fit
  obtain ⟨h, rfl⟩ := member
  exact (growth h.native U (fit.trans h.paid.refines)).onFullRoomWeakening h.paid.refines

/-- The weakened histories of carried histories are carried: they keep the paths and the ordinary tests, and their rooms
start later. Source: `02-flags.tex:305–336,659–697`; `04-calculus.tex:36–77,663–694`. -/
theorem weakenedSupply_carried (supply : PacketPathSupply C data) (carried : CarriedHistories data supply) :
    CarriedHistories data (weakenedSupply supply) := by
  intro h
  rcases h with h | ⟨s, w, rfl⟩
  · exact carried h
  · obtain ⟨tuned, power, refs⟩ := carried w.native
    refine ⟨tuned.mono ?_, power, fun t past => refs t (lt_of_le_of_lt ?_ past)⟩ <;>
      exact sub_le_sub_left w.paid.refines.2.2.2.2.2.2.2.2.2.2.1 _

/-- An evaluated family at the marks of its free paths whose members are states of a supply with carried histories.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:34–77,223–241,695–713,751–817`. -/
def MarkedHistories (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (Q : PacketRequest m n k b)
    (A : ControlledPacketTests F b (data.plan Q).working ι) (E : ∀ i, PacketEvaluation C (A.test i)) : Prop :=
  (∀ i, (E i).lift = mark (A.test i).path.freeLog) ∧ A.InAngularRooms ∧ data.carrier.Carries A ∧
  (∀ i j, (∀ z, (A.test i).ordinary.value z j = 0) → ∀ u, (A.test i).ordinary.real_reference u j = 0) ∧
  (∀ i d (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
    ∀ u, OrdinaryConstraint b M (fun j => ((A.test i).ordinary.real_reference u j : ℂ))) ∧
  ∃ (supply : PacketPathSupply C data) (history : ι → supply.History), CarriedHistories data supply ∧
    AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound ∧
    ∀ i, (supply.state (history i)).request = (data.plan Q).working ∧
      HEq ((supply.state (history i)).family.test ()) (A.test i) ∧
      ((supply.state (history i)).evaluation ()).lift = (E i).lift

set_option maxHeartbeats 1000000 in
/-- A family with carried histories at the marks lifts by itself at a weaker ready request, with carried histories at
the marks again. Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:34–77,223–241,695–713,751–817`. -/
theorem MarkedHistories.marked_lifts_of_admission {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {R Q : PacketRequest m n k b}
    {A : ControlledPacketTests F b (data.plan Q).working ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (held : MarkedHistories mark Q A E) (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data)
    (again : ∀ {κ : Type} (B : ControlledPacketTests F b (data.plan R).working κ) (G : ∀ i, PacketEvaluation C (B.test i)),
      MarkedHistories mark R B G → accepts.accepts R κ B G)
    (paid : PaysFiniteRequest (data.plan R).working (data.plan Q).working)
    (admission : data.Admits R (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl))
    (joins : (data.plan Q).working.retainedJoins = (data.plan R).working.retainedJoins)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder) (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) → (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      MarkedLift mark rooms accepts R A E atoms points K := by
  obtain ⟨marks, _, _, realZero, realAffine, supply, history, carried, growth, states⟩ := held
  let view (i : ι) : WeakenedPacketHistory supply :=
    ⟨history i, (data.plan R).working, (states i).1.symm ▸ paid,
      (congrArg PacketRequest.retainedJoins (states i).1).trans joins⟩
  let stored (i : ι) : (weakenedSupply supply).History := Sum.inr ⟨(view i).state, ⟨view i, rfl⟩⟩
  have weakened (i : ι) :
      HEq (((weakenedSupply supply).state (stored i)).family.test ()) ((A.test i).weaken paid.refines) :=
    packetTest_weaken_heq (states i).1 rfl (states i).2.1 (view i).paid.refines paid.refines
  let B := fullRoomWeakenFamily A paid.refines A.commonBound le_rfl
  let G := fullRoomWeakenEvaluation A paid.refines A.commonBound le_rfl E
  let K := ControlledPacketTests.complexSampleControl B
  refine ⟨K, fun points anchors ready domains => ?_⟩
  have past (i : ι) : (A.test i).workingAnchor - (data.plan R).working.backstep < (points i).re :=
    (sub_lt_self _ (data.plan R).working.backstep_positive).trans_le (anchors i)
  let L : ComplexPacketLiftFamily A E atoms points K := {
    request := R
    family := B
    evaluation := G
    covers := covers
    order := order
    supply := weakenedSupply supply
    history := stored
    history_request := fun _ => rfl
    history_test := weakened
    history_lifts := fun i => (states i).2.2
    freeLog := fun _ => rfl
    jets := fun _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
    input := fun _ => rfl
    anchor := anchors
    ready := ready
    common_bound := le_rfl
    small_jets := fun _ _ => le_rfl
    geometry_error := fun _ => le_rfl
    polylog_bound := B.polylog_bound
    buffer_bound := B.buffer_bound
    domains := fun i a used => PacketAtom.mem_domain_weaken (E i) paid.refines a (domains i a used) (past i)
    germs := by
      intro i a used left right
      have mark := (fullRoomWeakenEvaluation_atom A paid.refines A.commonBound le_rfl E i a).2.1
      let retained : RepresentativeAt a.function (a.evaluation (E i)).lift ((A.test i).input (points i)) :=
        ⟨right.representative, right.contains, right.same_lift.trans mark⟩
      exact left.same_germ retained }
  have carriedL : CarriedHistories data (weakenedSupply supply) := weakenedSupply_carried supply carried
  have growthL := weakenedSupply_growth supply growth
  have markedB : MarkedHistories mark R B G :=
    ⟨marks, admission.1, admission.2.1, realZero, realAffine, weakenedSupply supply, stored, carriedL, growthL,
      fun i => ⟨rfl, weakened i, (states i).2.2⟩⟩
  refine ⟨L, rfl, rooms.selected_angular R ι B admission (fun i => (G i).flag), again B G markedB,
    ⟨growthL, fun i sign j present => (A.test i).mem_weaken_domain paid.refines present (past i)⟩, carriedL, marks,
    fun i j old => ⟨old, realZero i j old⟩, fun i d M old => ⟨old, realAffine i d M old⟩⟩

#print axioms weakenedSupply_carried
#print axioms MarkedHistories.marked_lifts_of_admission

end Hilbert16.CleanRoom.JointGrowth
