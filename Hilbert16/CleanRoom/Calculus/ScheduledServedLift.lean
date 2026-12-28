import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The framed sample after paying the working reserve

Interpolate first at the admission. The selected sample lies at or
after its working anchor, so it remains in every incident band upon
restriction to the working cut. The original jet bounds, marks and
affine constraints are unchanged.
Source: `03-separation.tex:91–147,191–205,1211–1218`,
`04-calculus.tex:34–77,199–241,663–817,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Metric Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

theorem ScheduledScalarData.readLift {growth : PacketRequest m n k b → ℝ}
    (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    {ι : Type} {B : ControlledPacketTests F b (P.admission a) ι} (input : LiftAdmission V near B) :
    let A := P.reading a B
    ∃ E : ∀ i, PacketEvaluation C (A.test i), Nonempty (DifferentiatedPacketBounds A E) ∧
      TrackedMembers V near growth A E ∧ FamilyAdmittedAt V.carrier A (P.reserve a) := by
  intro A
  obtain ⟨O, box, tracked, paths, rules, angular, taylor, power, seed, lifts⟩ := input
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  have later (i : ι) : (B.test i).workingAnchor - (P.admission a).backstep ≤
      (A.test i).workingAnchor - (P.working a).backstep :=
    sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) _
  have read : TrackedRays V near A O box := tracked.of_later (fun _ => rfl) tracked.ordinary later
  have readRules (i : ι) : ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - (P.working a).backstep) :=
    (rules i).mono (later i)
  have readAngular : A.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have readTaylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder) :=
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) taylor
  have carried : V.carrier.Carries B :=
    V.carrier_carries.mpr ⟨rules, fun i => (power i).le, tracked.references, taylor⟩
  have admitted : FamilyAdmittedAt V.carrier A (P.reserve a) :=
    ⟨readAngular, CarriedFamily.weaken carried fit (fun _ => rfl),
      PreparedBefore.ofLiteral (P.reserve_nonnegative a) B ⟨angular, carried⟩ fit⟩
  obtain ⟨Y, _, _, family, _, grows, _⟩ := P.reply a ι B angular carried (fun i => weakenFlag (seed i) fit)
  have own (i : ι) : (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog := by
    have same : (Y.evaluation i).lift = (seed i).lift := funext fun s => funext fun j => Y.lifts i s j
    rw [same, ← (Y.same_inputs i).1]
    exact lifts i
  have held : TrackedMembers V near growth Y.family Y.evaluation :=
    ⟨⟨O, box, family.symm ▸ read⟩, family.symm ▸ paths, family.symm ▸ readRules,
      family.symm ▸ readAngular, family.symm ▸ readTaylor, own,
      ⟨V.power, V.room, le_rfl, fun i => (Y.side_power i).trans (power i)⟩, grows⟩
  have move : ∀ (T : ControlledPacketTests F b (P.working a) ι), Y.family = T →
      ∃ E : ∀ i, PacketEvaluation C (T.test i), Nonempty (DifferentiatedPacketBounds T E) ∧
        TrackedMembers V near growth T E := by
    rintro _ rfl
    exact ⟨Y.evaluation, ⟨Y.bounds⟩, held⟩
  obtain ⟨E, bounds, saved⟩ := move A family
  exact ⟨E, bounds, saved, admitted⟩

set_option maxHeartbeats 3200000 in
theorem exists_scheduledLiftWithAt (S : RoomService V near) {depth : RayDepth V.chart} (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScheduledScalarData V.carrier C growth) :
    ∃ jets₂ : ℕ, ∀ (a : P.Answer) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ (P.admission a) →
      (P.working a).ordinary.larger ⊆ near → 10 ≤ (P.working a).taylorOrder →
      ∃ (side back : ℝ), (P.admission a).backstep ≤ back ∧ ∀ {RQ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b RQ ι),
        max jets₂ (2 * jets₁ + 2) ≤ RQ.jetOrder → max jets₂ (2 * jets₁ + 2) ≤ RQ.taylorOrder →
        side ≤ RQ.minimumSideWeight →
        (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j) → back < RQ.backstep →
        12 ≤ RQ.taylorOrder → V.Carries A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
        A.InAngularRooms → SlackThinRooms depth A → ∀ μ : VanishingModulus,
        ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i, H.Ready (A.test i).path (points i).re) →
            (∀ i j e, 0 < e → e ≤ RQ.taylorOrder →
              ‖realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
            (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
            (∀ i, Blueprint.complexify ((A.test i).ordinary.real_reference (points i).re) ∈ (P.working a).ordinary.smaller) →
            ∃ (B : ControlledPacketTests F b (P.working a) ι) (E : ∀ i, PacketEvaluation C (B.test i)),
              Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
              FamilyAdmittedAt V.carrier B (P.reserve a) ∧
              B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
              (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
              (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
              (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
              ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.domain = univ ∧
                points i ∈ (B.test i).ordinary.domain ∧
                (B.test i).ordinary.value (points i) = (A.test i).ordinary.value (points i) ∧
                (∀ e ≤ RQ.taylorOrder - 2, ∀ j,
                  realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                    realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re) ∧
                (B.test i).workingAnchor ≤ (points i).re ∧ B.threshold.Ready (B.test i).path (points i).re ∧
                (∀ sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                  points i ∈ ((B.test i).geometry.room sign j).domain) ∧
                (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
                ∀ u : ℝ, (B.test i).ordinary.value u = Blueprint.complexify ((B.test i).ordinary.real_reference u) := by
  obtain ⟨jets, ready⟩ := exists_servedAdmissionLift S (depth := depth) anchors
  refine ⟨jets, fun a {_} serves within order => ?_⟩
  obtain ⟨side, back, large, lift⟩ := ready (P.admission a) serves within order
  refine ⟨side, back, large, fun {_ _} A jet taylor small angles later twelve carried paths angular thin μ => ?_⟩
  obtain ⟨K, H, names, samples⟩ := lift A jet taylor small angles later twelve carried paths angular thin μ
  refine ⟨K, H, names, fun points anchor far slow nonreal incident ordinary => ?_⟩
  obtain ⟨B, admitted, common, jetsB, error, polylog, buffer, facts⟩ :=
    samples points anchor far slow nonreal incident ordinary
  obtain ⟨E, bounds, tracked, active⟩ := P.readLift a admitted
  refine ⟨P.reading a B, E, bounds, tracked, active, common, jetsB, error, polylog, buffer, fun i => ?_⟩
  obtain ⟨free, whole, domain, value, jetEq, before, threshold, band, affine, axis⟩ := facts i
  exact ⟨free, whole, domain, value, jetEq, before, threshold, fun sign j here =>
    (B.test i).mem_weaken_domain (refines_replyReference (P.working a) (P.reserve_nonnegative a))
      (band sign j here) ((sub_lt_self _ (P.working a).backstep_positive).trans_le before), affine, axis⟩

#print axioms ScheduledScalarData.readLift
#print axioms exists_scheduledLiftWithAt

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
