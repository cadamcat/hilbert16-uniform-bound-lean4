import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared scalar reply on the common ordinary box

The earlier family is read with the threshold of the working tests.
This keeps the input path, the seed and the marked values of the
list occurrence. The selected truncations still pay the transition
at each band and the growth for every smaller finite demand.
Source: `03-separation.tex:91–147,191–205`,
`04-calculus.tex:34–77,95–109,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}
  {ι : Type} {W : PacketRequest m n k b} {G : PacketRequest m n k b → ℝ}
  {credit : ℝ} {pos : 0 ≤ credit}

set_option maxHeartbeats 1500000 in
theorem PreparedListAnswerData.gapCutoffs (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q)
    (e : Fin v) (x : D.Answer) (active : D.On x univ)
    (O : OrdinaryRoom n b) (inside : O.larger ⊆ ((D.working x).member e).ordinary.larger)
    {angles : Fin m → ℝ} (low : ∀ j, 0 < angles j) :
    let Z := (((D.working x).member e).lowerAngles angles low).withRoom O
    ∃ cuts : WorkingCuts (Y e).core Z,
      ∀ (ι : Type) (B : ControlledPacketTests F b (Z.familyAdmission (D.reserve x) (D.reserve_nonnegative x)) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (Z.refines_familyAdmission (D.reserve_nonnegative x)) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation (Y e).core (A.test i), ScalarReplyWithCutoffs A cuts seed (g e) 0 0 := by
  intro Z
  let W := (D.working x).member e
  let S := (D.scheduledScalar shape e).withAngularCap (shape e) angles low
  let a : S.Answer := ⟨(x, W.ordinary), D.on_subset x univ {e} (subset_univ _) active, subset_rfl, subset_rfl⟩
  refine ⟨(S.cuts a).onRoom O, fun I B angular carried seed => ?_⟩
  let X : ControlledPacketTests F b (S.admission a) I :=
    packetFamilyOnOrdinaryRoom B W.ordinary (PacketFamilyOrdinaryRange.of_box_subset B W.ordinary inside)
  have pay : V.carrier.Carries X :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  let flags (i : I) : PacketFlagEvaluation (Y e).core ((S.reading a X).test i) := { seed i with }
  let A := B.weaken (Z.refines_familyAdmission (D.reserve_nonnegative x)) rfl
  have within : PacketFamilyOrdinaryRange (S.reading a X) O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact ScalarReplyWithCutoffs.onOrdinaryRoom (shape e) within (S.reply a I X angular pay flags)

set_option maxHeartbeats 1100000 in
theorem gapReplyAtTests {cuts : WorkingCuts K W}
    (reply : ∀ (ι : Type) (B : ControlledPacketTests F b (W.familyAdmission credit pos) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (W.refines_familyAdmission pos) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), ScalarReplyWithCutoffs A cuts seed G 0 0)
    (B : ControlledPacketTests F b (W.familyAdmission credit pos) ι)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation K (A.test i))
    (same : ∀ i, A.test i = (B.test i).weaken (W.refines_familyAdmission pos))
    (angular : B.InAngularRooms) (held : ChartCarries V.chart V.power B) :
    ∃ O : FlagPacketResponse A seed,
      O.family.test = A.test ∧ O.KeepsJoins ∧
      PlannedCuts (cuts.plan (R := W) ⟨W.refines_refl, fun _ h => h, le_rfl, le_rfl⟩) O ∧
      (∀ Q, Q.Refines W → PacketLabelGrowth O.family O.evaluation Q (G Q)) ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets O far ∧ ResponseSourceLosses O := by
  let X := withReadingThreshold B A (fun i => (congrArg PacketTest.path (same i)).symm)
  let Y := X.weaken (W.refines_familyAdmission pos) rfl
  have tests : A.test = Y.test := funext same
  have pay : ChartCarries V.chart V.power X :=
    ⟨held.tuned, held.side_power, held.references, held.taylor⟩
  obtain ⟨O, _, _, eq, planned, growth, far, named, targets, losses⟩ :=
    reply ι X angular pay (flagsOnReading tests seed)
  let output := O.onInputTests tests rfl seed
  have agrees : output.family.test = A.test := (congrArg ControlledPacketTests.test eq).trans tests.symm
  refine ⟨output, agrees, ⟨?_, ?_⟩, planned, growth, far, named, ?_, losses⟩
  · intro i j
    rw [agrees]
  · intro i sign j u _ _
    rw [agrees]
  · intro i z ready
    have read : ForwardTarget Y far i z := by
      unfold ForwardTarget at ready ⊢
      rw [← congrFun tests i]
      exact ready
    obtain ⟨room, bound⟩ := targets i z read
    exact ⟨fun past => room (congrFun tests i ▸ past), bound⟩

#print axioms PreparedListAnswerData.gapCutoffs
#print axioms gapReplyAtTests

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
