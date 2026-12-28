import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Marked member histories at the prepared working cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) {V : RoomComplexPathSupply C Ctx}

/-- An existing marked member family can use the prepared output cut. Its earlier admitted
family comes from the same tests and its histories retain their chart carriage and marks.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:36–77,223–241,663–817`. -/
theorem reservedMarkedLifts_onExistingHistories
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {R Q : PacketRequest m n k b}
    (ready : PreparedComplexReady (S.datum regime prepare order coherence) V S.native R Q)
    {ι : Type} {A : ControlledPacketTests F b (S.plan Q).working ι}
    {E : ∀ i, PacketEvaluation Out (A.test i)}
    (held : MarkedHistories (data := S.datum regime prepare order coherence) mark Q A E)
    (accepts : DatumEvaluationRooms Out (S.datum regime prepare order coherence))
    (again : ∀ {κ : Type} (B : ControlledPacketTests F b (S.plan R).working κ)
      (G : ∀ i, PacketEvaluation Out (B.test i)),
      MarkedHistories (data := S.datum regime prepare order coherence) mark R B G → accepts.accepts R κ B G)
    (atoms : List (PacketAtom Out)) (jets : order ≤ (S.plan R).working.jetOrder)
    (μ : VanishingModulus) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ,
        SamplePoints (data := S.datum regime prepare order coherence) (Q := Q) R A E atoms μ H points →
        MarkedLift mark (S.reservedSampleRooms regime prepare coherence) accepts R A E atoms points K := by
  let data := S.datum regime prepare order coherence
  obtain ⟨_, joins, earlier, _, _⟩ := ready
  let cut := (S.plan R).working.refines_familyAdmission (S.reserve_nonnegative R)
  have paid : PaysFiniteRequest (S.plan R).working (S.plan Q).working :=
    (show PaysFiniteRequest (S.plan R).working
      ((S.plan R).working.familyAdmission (S.reserve R) (S.reserve_nonnegative R)) from
      ⟨cut, fun _ h => h, le_rfl, le_rfl⟩).trans
      (earlier.trans (plannedRequest_pays (S.plan Q)))
  have readEarlier := earlier.refines.trans (S.plan Q).refines
  have kept : (S.plan Q).working.retainedJoins = (S.plan R).working.retainedJoins :=
    (S.plan_joins Q).trans (joins.trans (S.plan_joins R).symm)
  have admission : data.Admits R (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl) := by
    let B := fullRoomWeakenFamily A readEarlier A.commonBound le_rfl
    have angular := held.2.1
    have carried := held.2.2.1
    refine ⟨ControlledPacketTests.InAngularRooms.of_refines paid.refines (fun _ => rfl) angular,
      CarriedFamily.weaken carried paid.refines (fun _ => rfl), S.reserve_nonnegative R, ?_⟩
    exact ⟨⟨B, ⟨ControlledPacketTests.InAngularRooms.of_refines readEarlier (fun _ => rfl) angular,
      CarriedFamily.weaken carried readEarlier (fun _ => rfl)⟩,
      fun i => (PacketTest.weaken_trans (A.test i) cut readEarlier).symm⟩⟩
  obtain ⟨K, lift⟩ := held.marked_lifts_of_admission (S.reservedSampleRooms regime prepare coherence) accepts
    again paid admission kept (fun _ h => (List.not_mem_nil h).elim) jets atoms
  exact ⟨K, A.threshold, fun e used => ⟨e, used, rfl⟩,
    fun points sample => lift points sample.anchor sample.ready sample.inside⟩

#print axioms reservedMarkedLifts_onExistingHistories

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
