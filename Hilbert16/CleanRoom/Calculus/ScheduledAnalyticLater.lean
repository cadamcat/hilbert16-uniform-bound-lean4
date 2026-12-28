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
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticInitial
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticRooms
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticSelected
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticWindowList
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFullLater
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledSettledSelection
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
/-! # The later analytic selector at a fixed inventory

The probe order and the list of Taylor factors bound the old
request. The earlier floor is chosen for that entire class. After
the numerical choice, select the old answer at the common ceiling
and settle its free angles without moving its retained joins.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,407–432,494–537,623–652`. -/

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

local notation "settled" => S.settle shape
local notation "dataAt" => scheduledAnalyticData c₀ input H rm free (settled) place
  isContext isInput ordinary marks backgrounds positive

set_option maxHeartbeats 4800000 in
theorem scheduledAnalyticLaterTracked (floors : S.UniformFloors)
    (preserves : SourcePlanPreserves (core H rm))
    (A : ScheduledAnalyticAnswer (settled) w) (P : Set (Fin w))
    (some : P.Nonempty) (on : ScheduledAnalyticAnswer.On c₀ input H rm (settled) place A P)
    (R₀ : ListRequest m n k w b) (limit : ℕ)
    {zone : Set (ComplexSpace n)} {cap : Fin m → ℝ} {level : ℕ} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
    {good : PacketRequest m n k b → Prop}
    (opened : IsOpen zone) (centre : Blueprint.complexify b ∈ zone) (low : ∀ j, 0 < cap j)
    (read : TrackedListWindow c₀ input H rm V G place P good R₀ zone cap level reserve reserve0) :
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r),
      ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
        (∀ e ∈ P, LaterRequestExtension ((A.working (settled)).member e) (R.member e)) →
        (∀ e ∈ P, HeldItemsCovered ((A.working (settled)).member e) (R.member e)) →
        (∀ e ∈ P, HeldEntryPrefixes ((A.working (settled)).member e) (R.member e)) →
        (∀ j ∈ (A.working (settled)).controls.retainedJoins, (A.working (settled)).controls.maximumJoinEpsilon j ≤ cap j) →
        (AnalyticCallerFits H rm free (settled) place A P R → closure R.controls.ordinary.larger ⊆ zone) →
        ∃ next, (dataAt).FittedLater A P R next ∧ (dataAt).FullFloor next P r pos ∧
          (((dataAt).working next).controls.jetOrder ≤ B ∧ ((dataAt).working next).controls.taylorOrder ≤ B) ∧
          (dataAt).reserve next ≤ B ∧ ∀ e ∈ P, place e = none → good (((dataAt).working next).member e) := by
  let old := A.inner.inner
  let active := appendReads c₀ input place P
  let original := (S.working old).controls
  let base := preparedAppendGather c₀ input H rm (settled) place A.inner P R₀ R₀.controls
  obtain ⟨i, hi⟩ := some
  let x := appendOperand c₀ input (place i) none
  have hx : x ∈ active := ⟨i, hi, none, rfl⟩
  obtain ⟨bound, floor, floor0, select⟩ :=
    floors.laterAtCap old active ⟨x, hx⟩ on.1 base (max limit level)
  let upper := max 1 (max bound ⌈reserve⌉₊)
  have oldBound : bound ≤ upper := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨upper, min floor 1 / 2, half_pos (lt_min floor0 one_pos), ?_⟩
  intro R joins same jet taylor advance held entries angles covers
  obtain ⟨room, sm, lg, inside, fit, keep⟩ :=
    scheduledAnalyticBox c₀ input H rm free (settled) place A P R on advance opened centre covers
  let O := probeOrders level (R.controls.withRoom room)
  have changeRoom : LaterRequestExtension R.controls O :=
    laterExtension_trans (later_withRoom R.controls sm lg) (probeOrders_later level _)
  have before := (later_withItems.mp (advance i hi)).1
  have next := (later_iff.mp changeRoom).1
  have numerical : LaterControls ((settled).working A.inner).controls O :=
    ⟨before.toPaysControls.trans next.toPaysControls,
      fun j hj => (before.ceilings j hj).trans (next.ceilings j (before.controls.joins hj))⟩
  let asks := preparedAppendGather c₀ input H rm (settled) place A.inner P R O
  have later := preparedAppendGather_later c₀ input H rm (settled) place A.inner P R O A.items
    (fun e he => (on.2.2 e he).1) advance numerical
  have guarded := scheduledAnalyticGather_held c₀ input H rm (settled) place preserves A P R on held entries O
  have prev (e) : LaterRequestExtension ((S.working old).member e) (asks.member e) :=
    laterExtension_trans (PreparedListAnswerData.Settlement.later shape A.inner e) (later e)
  have paid (e) : HeldItemsCovered ((S.working old).member e) (asks.member e) :=
    let h := (guarded e).1
    ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩
  have capped (j) (hj : j ∈ original.retainedJoins) : original.maximumJoinEpsilon j ≤ cap j :=
    ((PreparedListAnswerData.Settlement.later shape A.inner x).2.1 j hj).trans (angles j hj)
  obtain ⟨a, picked, precision, below, orders⟩ := select cap low asks joins
    (fun e _ => preparedAppendGather_items c₀ input H rm (settled) place A.inner P R₀ R
      R₀.controls O joins same e) (max_le_max jet le_rfl) (max_le_max taylor le_rfl)
    (fun e _ => prev e) (fun e _ => paid e) (fun e _ j hj => (guarded e).2 j hj) capped
  have controls : PaysControls O (S.working a).controls :=
    (pays_iff.mp (picked.2.1 x hx).1).1.of_withItems
  obtain ⟨side, angle, pos, admission⟩ := read R joins same (S.working a).controls picked.2.2.1
    (fun j _ => below j) ((le_max_right _ _).trans controls.controls.jet)
    ((le_max_right _ _).trans controls.controls.taylor) ((closure_mono controls.controls.larger).trans inside)
  let a' : PreparedListAnswerData.Settlement S := ⟨a, side, angle, pos⟩
  have selected := PreparedListAnswerData.Settlement.fittedAt shape A.inner a'
    (R := asks) (part := active) (fun e _ => later e) picked
  have full := PreparedListAnswerData.FullFloor.settle shape a' precision
  obtain ⟨B, fitted, inner, eq, reserveEq, item⟩ := scheduledAnalyticSelected c₀ input H rm free (settled) place
    isContext isInput ordinary marks backgrounds positive A P ⟨i, hi⟩ on R advance O next.toPaysControls
    rfl fit keep a' selected floor0 full reserve0 (fun e he h => (admission e he h).1)
  refine ⟨B, fitted, ?_, ?_, ?_, ?_⟩
  · subst floor
    exact scheduledAnalyticData_floor c₀ input H rm free (settled) place isContext isInput ordinary
      marks backgrounds positive B P
  · change (((settled).working B.inner).controls.jetOrder ≤ upper ∧
      ((settled).working B.inner).controls.taylorOrder ≤ upper)
    rw [inner]
    exact ⟨orders.1.1.trans oldBound, orders.1.2.trans oldBound⟩
  · change max 1 (max ((settled).reserve B.inner) B.analyticReserve) ≤ (upper : ℝ)
    rw [inner, reserveEq]
    exact max_le (by exact_mod_cast (show 1 ≤ upper from le_max_left _ _))
      (max_le (orders.2.trans (Nat.cast_le.mpr oldBound))
        ((Nat.le_ceil reserve).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))))
  · intro e he h
    change good (((settled).working B.inner).controls.withItems (B.items e))
    rw [inner, item e h]
    exact (admission e he h).2

#print axioms scheduledAnalyticLaterTracked

set_option maxHeartbeats 4800000 in
theorem scheduledAnalyticLater (floors : S.UniformFloors)
    (windows : AnalyticWindows c₀ input H rm V G) (injective : Function.Injective place)
    (preserves : SourcePlanPreserves (core H rm))
    (A : ScheduledAnalyticAnswer (settled) w) (P : Set (Fin w))
    (some : P.Nonempty) (on : ScheduledAnalyticAnswer.On c₀ input H rm (settled) place A P)
    (R₀ : ListRequest m n k w b) (limit : ℕ) :
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r) (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
        (∀ e ∈ P, LaterRequestExtension ((A.working (settled)).member e) (R.member e)) →
        (∀ e ∈ P, HeldItemsCovered ((A.working (settled)).member e) (R.member e)) →
        (∀ e ∈ P, HeldEntryPrefixes ((A.working (settled)).member e) (R.member e)) →
        (∀ j ∈ (A.working (settled)).controls.retainedJoins, (A.working (settled)).controls.maximumJoinEpsilon j ≤ cap j) →
        (AnalyticCallerFits H rm free (settled) place A P R → closure R.controls.ordinary.larger ⊆ zone) →
        ∃ next, (dataAt).FittedLater A P R next ∧ (dataAt).FullFloor next P r pos ∧
          (((dataAt).working next).controls.jetOrder ≤ B ∧ ((dataAt).working next).controls.taylorOrder ≤ B) := by
  obtain ⟨zone, cap, level, reserve, reserve0, opened, centre, low, read⟩ :=
    windows.forList injective P (S.working A.inner.inner).controls R₀
  have serve : TrackedListWindow c₀ input H rm V G place P (fun _ => True) R₀ zone cap level reserve reserve0 := by
    intro R joins same O retained held jet taylor fit
    obtain ⟨side, angle, pos, paid⟩ := read R joins same O retained held jet taylor fit
    exact ⟨side, angle, pos, fun e he h => ⟨paid e he h, trivial⟩⟩
  obtain ⟨B, r, pos, chooseAt⟩ := scheduledAnalyticLaterTracked c₀ input H rm free S shape place
    isContext isInput ordinary marks backgrounds positive floors preserves A P some on R₀ limit opened centre low serve
  refine ⟨B, r, pos, zone, cap, opened, centre, low, ?_⟩
  intro R joins same jet taylor advance held entries angles covers
  obtain ⟨next, fitted, paid, bounds, _⟩ := chooseAt R joins same jet taylor advance held entries angles covers
  exact ⟨next, fitted, paid, bounds⟩

#print axioms scheduledAnalyticLater

end Hilbert16.CleanRoom.PositiveAnalytic
