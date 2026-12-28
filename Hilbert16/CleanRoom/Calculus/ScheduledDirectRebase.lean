import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.ReservedWindowContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPhase
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowAdvance
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowTrackedLater
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # Common displacement of the native families on a solved chart

Choose the next scalar with its phase word and the original ordinary
room fit. One displacement suffices for the family. Every later shift
uses the prescribed paths, with the same held contours and a tracked
restriction of the old rooms.
Source: `03-separation.tex:91–147,191–205,1211–1287,1335–1392`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan

open Filter Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.CleanRoom.Series
open Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}
  (plan : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)

set_option maxHeartbeats 4800000 in
theorem guardedRebase (R : PacketRequest m n k b) (old : SelectedHistoryFamily (plan.supply advance) 2 R)
    (certified : plan.certified advance R old)
    (R' : PacketRequest m n k b) (later : LaterRequestExtension R R')
    (items : HeldItemsCovered R R') (entries : HeldEntryPrefixes R R')
    (range : ∀ q sign (j : Fin m) z, z ∈ ((old.family.test q).geometry.room sign j).domain →
      (old.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (fit : OrdinaryRoomFits C (R.withRoom R'.ordinary) R') :
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ next : SelectedHistoryFamily (plan.supply advance) 2 R'',
        next.Exact ∧ next.StartFloor ∧ old.Successor shift next ∧ ExpressionsKept old.family next.family ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase next.family ∧ plan.certified advance R'' next ∧ next.GrowthAt R' growth ∧
        ∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test i).geometry.room sign j).domain := by
  obtain ⟨a, rfl, held⟩ := certified
  let R := P.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', payment, extension, joins', fits⟩ := plan.selected a Q (withPhase_later _ later)
    ⟨items.labels, items.uses, items.normalizations, items.transitions, items.earlierTransitions⟩ entries
  obtain ⟨large, fitted⟩ := fits (withPhase_fits _ fit)
  let W := P.admission a'
  have refines : R'.Refines (P.working a') := (withPhase_refines R' _).trans payment.refines
  have word : [] ∈ (P.working a').derivatives := payment.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < (P.working a').backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans payment.refines.2.2.2.2.2.2.2.2.2.2.1)
  have readingBack : (P.working a').backstep ≤ W.backstep :=
    le_add_of_nonneg_right (P.reserve_nonnegative a')
  obtain ⟨O, box, tracked⟩ := held.trackedWindow
  obtain ⟨p, low, high, power⟩ := held.power
  obtain ⟨⟨roomSide, eps⟩, _, angular⟩ := held.angular
  have angles (i : ℕ) (j : Fin m) : (old.family.test i).geometry.epsilon j = eps j := (angular i).1 j
  have positive (j : Fin m) : 0 < eps j := by
    rw [← angles 0 j]
    exact (old.family.test 0).geometry.epsilon_positive j
  have kept (i : ℕ) (j : Fin m) (here : j ∈ R.retainedJoins) :
      (old.family.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j :=
    ((old.family.test i).join_epsilon_guard j).trans (extension.2.1 j here)
  obtain ⟨ordinary, contains⟩ := exists_ordinaryRoom_containing b tracked.compact
  let bound := max W.jetOrder W.taylorOrder
  have jet : W.jetOrder ≤ bound := le_max_left _ _
  have taylor : W.taylorOrder ≤ bound := le_max_right _ _
  obtain ⟨_, _, lead, lead0, starts⟩ := windowInnerRequest_servesStarts (plan.window bound) W jet taylor (plan.limit a') ordinary
    R.retainedJoins roomSide eps positive (fun j here => (angles 0 j) ▸ kept 0 j here)
  obtain ⟨p', delay, B, seed, low', upper, L, _⟩ :=
    tracked.later_with_phase (W := W) plan.service plan.regime old.forward positive angular
      (fun i => (old.evaluation i).flag) held.lifts low high (fun i => (power i).ge)
      (shorter.trans_le readingBack) kept ordinary contains lead0 starts plan.backgrounds
      (P.horizontalPhase a' word) (ControlFit.of_refines W.refines_refl)
      Subset.rfl (enter := 0) (fun i sign j z here _ => by
        have h := range i sign j z here
        rw [tracked.ordinary i, O.test_value] at h
        exact large h) 0
  let minimum := max delay (max 0 (W.backstep - R.backstep))
  have min0 : 0 ≤ minimum := (le_max_left _ _).trans (le_max_right _ _)
  have before : W.backstep - R.backstep ≤ minimum := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P.working a', refines, extension, fitted, joins', payment.collar, minimum, min0, ?_, fun shift far => ?_⟩
  · linarith only [before, readingBack]
  let selected : LaterWindowAtSelectedContours V near O box R.retainedJoins old.family
      (fun i => (old.evaluation i).flag) delay p' B seed :=
    ⟨L.tests, L.tracked, L.angular, L.taylor, L.rates, UniformHorizontalPhase.on_goodContours L.phase,
      L.path, L.side_power, L.collars⟩
  obtain ⟨Z, exactZ, successor, expressions, clock, _, phase, _, _, _, next, _, inRooms, _, certifiedZ, _⟩ :=
    P.windowAdvance a' _ (plan.records advance subset_rfl a') old held selected
      low' (upper.le.trans high) ((le_max_left _ _).trans far) (before.trans far)
  have floor : Z.StartFloor := by
    refine Eventually.of_forall fun q => ?_
    rw [(Z.family.test q).geometry_backstep]
    linarith
  refine ⟨Z, exactZ, floor, successor, expressions, clock, phase L.phase, certifiedZ,
    fun demand ext => ?_, fun q sign j z here => L.rooms q sign j (inRooms q sign j here)⟩
  have grows := next.labels demand (ext.refines.trans refines)
  refine ⟨grows, fun q => ?_⟩
  obtain ⟨_, state⟩ := exactZ q
  rw [state]
  exact framePolyLabelGrowth_reindex _ _ _ _ _ grows

#print axioms guardedRebase

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan
