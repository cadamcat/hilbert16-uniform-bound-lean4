import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowDatumAdmissionAtReserve
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # The angular response at a reserved sheet trial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {D : PacketData K} {supply : RoomComplexPathSupply K D}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {n₀ : ℕ} {b₀ : Space n₀} {R₀ : PacketRequest m n₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R₀ ι}
  {room : Set (ComplexSpace n)} {order : ℕ} {X : WindowFrameTrials C room order A}
  {power lead : ℝ}

/-- Read the native cleaned transitions on the literal working tests of the
selected earlier admission, at the same path marks as the sheet trials.
Source: `03-separation.tex:91–147`; `04-calculus.tex:42–77,494–537,839–869`. -/
theorem WindowFrameServing.exists_cleaned_reply_of_admission
    (S : WindowFrameServing C mark power (D.plan Q).working X)
    (reply : RepliesAfterUsing .bounded D supply mark Q R (sourceCleanupCut K R) lead)
    (full : FullForwardData D) (floor : FloorAfterStarts S.actual)
    (admitted : D.Admits Q S.actual)
    (seed : ∀ i, PacketFlagEvaluation K (S.actual.test i))
    (same : ∀ i, (seed i).lift = (S.seed i).lift) :
    ∃ O : FlagPacketResponse S.actual seed, O.KeepsJoins ∧
      TargetCleanedTransitionsAfter (sourceCleanupCut K R) lead O := by
  obtain ⟨controls, within⟩ :=
    ControlledPacketTests.exists_windowControls S.angular admitted.2.1.tuned floor S.buffers S.taylor
  have marks (i : ι) : (seed i).lift = mark (S.actual.test i).path.freeLog :=
    (same i).trans ((S.lifts i).trans (congrArg mark (S.free_log i)).symm)
  obtain ⟨taylor, _, _⟩ := within.jets
  have room := supply.rooms.selected_angular Q ι S.actual admitted seed
  obtain ⟨O, keeps, _, _, _, _, _, _, _, clean⟩ :=
    reply ι S.actual seed (full.covers Q S.actual) S.angular admitted.2.1 ⟨controls, within⟩
      marks S.actual.cap_control room taylor S.threshold_rateGap
  exact ⟨O, keeps, clean⟩

/-- At the same trial points, the longer serving yields the cleaned reply
of the working request and its earlier admission. No new path or seed mark
is chosen when shortening the cut.
Source: `04-calculus.tex:42–77,494–537,839–869`. -/
theorem WindowFrameServing.exists_cleaned_reply_atReserve
    {V : ServedChart C} {X' : WindowFrameTrials V.chart room order A}
    {high : PacketRequest m n k b}
    (long : WindowFrameServing V.chart V.mark V.power high X')
    (fit : ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)).Refines high)
    (angles : high.maximumJoinEpsilon = (D.plan Q).working.maximumJoinEpsilon)
    (paid : (D.plan Q).working.taylorOrder ≤ high.jetOrder)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (late : ∀ i, (long.actual.test i).workingAnchor - (D.plan Q).working.backstep < (X'.point i).re)
    (carry : ∀ B : ControlledPacketTests F b
        ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι,
      V.carrier.Carries B → D.carrier.Carries B)
    (floor : FloorAfterStarts long.actual)
    (background : K.background = V.chart.background) (logarithm : K.logarithm = V.chart.logarithm)
    (reply : RepliesAfterUsing .bounded D supply V.mark Q R (sourceCleanupCut K R) lead)
    (full : FullForwardData D) :
    ∃ reading : WindowFrameServing V.chart V.mark V.power (D.plan Q).working X',
      D.Admits Q reading.actual ∧
      (∀ i, reading.actual.test i = (long.actual.test i).weaken
        (((D.plan Q).working.refines_familyAdmission (D.familyReserve_nonnegative Q)).trans fit)) ∧
      reading.actual.threshold = long.actual.threshold ∧
      let seed := fun i => Seed.onFrame background logarithm (reading.seed i)
        ((reading.seed i).lift true V.chart.firstBand)
      ∃ O : FlagPacketResponse reading.actual seed, O.KeepsJoins ∧
        TargetCleanedTransitionsAfter (sourceCleanupCut K R) lead O := by
  obtain ⟨reading, admitted, tests, threshold⟩ :=
    long.exists_admittedReading_atReserve D Q fit angles paid explicit late carry
  have readingFloor : FloorAfterStarts reading.actual := by
    intro i u after
    rw [tests i] at after ⊢
    exact floor i u (((long.actual.test i).commonStart_le_weakenCut
      (((D.plan Q).working.refines_familyAdmission (D.familyReserve_nonnegative Q)).trans fit)).trans_lt after)
  exact ⟨reading, admitted, tests, threshold,
    reading.exists_cleaned_reply_of_admission reply full readingFloor admitted _ (fun _ => rfl)⟩

#print axioms WindowFrameServing.exists_cleaned_reply_atReserve

#print axioms WindowFrameServing.exists_cleaned_reply_of_admission

end Hilbert16.CleanRoom
