import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticLater
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticRooms
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledFitHistory
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRecordedClass
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedInitial
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # The later analytic answer at the recorded angles

At a held join the nominal ceilings for the next answer are already
paid. When the words are unchanged the entire proposed ordinary room
is within the recorded neighborhood, even if the labels and transition
budgets elsewhere have changed.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain) (S : PreparedListAnswerData V Y G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (place : Fin w → Option (Fin v))
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)
  (f : ∀ N, BandwiseFit c₀ input H rm V G N)

local notation "settled" => S.settle shape
local notation "dataAt" => scheduledAnalyticData c₀ input H rm free (settled) place
  isContext isInput ordinary marks backgrounds positive
local notation "record" => (fun e R => place e = none → BandwiseFit.Recorded f R)
local notation "recordedData" => PreparedListAnswerData.tracked (dataAt) record

theorem BandwiseFit.listClass (injective : Function.Injective place)
    (A R₀ : ListRequest m n k w b) (P : Set (Fin w))
    (ok : ∀ e ∈ P, place e = none → BandwiseFit.Recorded f (A.member e)) :
    ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (level : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      TrackedListWindow c₀ input H rm V G place P (BandwiseFit.Recorded f) R₀ zone cap level reserve reserve0 ∧
      ∀ R : ListRequest m n k w b, (∀ e ∈ P, R.items e = R₀.items e) →
        (∀ e ∈ P, LaterRequestExtension (A.member e) (R.member e)) →
        (∀ e ∈ P, place e = none → BandwiseFit.UniformGeometry f ∨
          (R.member e).derivatives ⊆ (A.member e).derivatives) →
        closure R.controls.ordinary.larger ⊆ zone ∧
        ∀ j ∈ A.controls.retainedJoins, A.controls.maximumJoinEpsilon j ≤ cap j := by
  by_cases used : ∃ e ∈ P, place e = none
  · obtain ⟨e, he, last⟩ := used
    let Q := R₀.member e
    let D := f (Q.derivatives.sup List.length)
    refine ⟨BandwiseFit.room f Q, BandwiseFit.ceiling f Q, D.bound, D.reserve, D.reserve0,
      D.opened, D.centre, BandwiseFit.positive f Q, BandwiseFit.atPart f injective last R₀, ?_⟩
    intro R same later words
    exact BandwiseFit.earlier f he same (ok e he last) (later e he) (words e he last)
  · refine ⟨univ, A.controls.maximumJoinEpsilon, 0, 0, le_rfl, isOpen_univ, mem_univ _,
      A.controls.maximumJoinEpsilon_positive, ?_, fun _ _ _ _ => ⟨subset_univ _, fun _ _ => le_rfl⟩⟩
    intro R _ _ O _ _ _ _ _
    exact ⟨O.minimumSideWeight, O.maximumJoinEpsilon, O.maximumJoinEpsilon_positive,
      fun i hi last => (used ⟨i, hi, last⟩).elim⟩

set_option maxHeartbeats 4700000 in
theorem scheduledTrackedLater (floors : S.UniformFloors)
    (injective : Function.Injective place) (preserves : SourcePlanPreserves (core H rm))
    (A : (recordedData).Answer) (P : Set (Fin w)) (some : P.Nonempty) (on : (recordedData).On A P)
    (R₀ : ListRequest m n k w b) (limit : ℕ) :
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r),
      ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
        (∀ e ∈ P, LaterRequestExtension (((recordedData).working A).member e) (R.member e)) →
        (∀ e ∈ P, HeldItemsCovered (((recordedData).working A).member e) (R.member e)) →
        (∀ e ∈ P, HeldEntryPrefixes (((recordedData).working A).member e) (R.member e)) →
        (∀ e ∈ P, place e = none → BandwiseFit.UniformGeometry f ∨
          (R.member e).derivatives ⊆ (((recordedData).working A).member e).derivatives) →
        ∃ next, (recordedData).FittedLater A P R next ∧ (recordedData).FullFloor next P r pos ∧
          (((recordedData).working next).controls.jetOrder ≤ B ∧ ((recordedData).working next).controls.taylorOrder ≤ B) ∧
          (recordedData).reserve next ≤ B := by
  obtain ⟨zone, cap, level, reserve, reserve0, opened, centre, low, read, earlier⟩ :=
    BandwiseFit.listClass c₀ input H rm place f injective ((recordedData).working A) R₀ P on.2
  obtain ⟨B, r, pos, select⟩ := scheduledAnalyticLaterTracked c₀ input H rm free S shape place
    isContext isInput ordinary marks backgrounds positive floors preserves A P some on.1 R₀ limit
    opened centre low read
  refine ⟨B, r, pos, ?_⟩
  intro R joins same jet taylor advance held entries words
  obtain ⟨room, angles⟩ := earlier R same advance words
  obtain ⟨next, fitted, paid, bounds, credit, ok⟩ :=
    select R joins same jet taylor advance held entries angles (fun _ => room)
  exact ⟨next, fitted.tracked record ok, paid.tracked record, bounds, credit⟩

set_option maxHeartbeats 3700000 in
theorem scheduledTrackedReserved (floors : S.UniformFloors)
    (injective : Function.Injective place) (preserves : SourcePlanPreserves (core H rm)) :
    (recordedData).ReservedLater := by
  intro A P some on R₀ limit
  obtain ⟨zone, cap, level, reserve, reserve0, opened, centre, low, read, _⟩ :=
    BandwiseFit.listClass c₀ input H rm place f injective ((recordedData).working A) R₀ P on.2
  obtain ⟨B, r, pos, select⟩ := scheduledAnalyticLaterTracked c₀ input H rm free S shape place
    isContext isInput ordinary marks backgrounds positive floors preserves A P some on.1 R₀ limit
    opened centre low read
  refine ⟨B, r, pos, zone, cap, opened, centre, low, ?_⟩
  intro R joins same jet taylor advance held entries angles room
  obtain ⟨next, fitted, paid, bounds, _, ok⟩ :=
    select R joins same jet taylor advance held entries angles room
  exact ⟨next, fitted.tracked record ok, paid.tracked record, bounds⟩

#print axioms scheduledTrackedReserved
#print axioms BandwiseFit.listClass
#print axioms scheduledTrackedLater

end Hilbert16.CleanRoom.PositiveAnalytic
