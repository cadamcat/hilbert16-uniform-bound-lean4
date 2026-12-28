import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistoryClass
import Hilbert16.CleanRoom.Calculus.PreparedWindowLater
import Hilbert16.CleanRoom.Calculus.PreparedWindowRays
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedSuccessor
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorClass
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedLater
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
/-! # The prepared class of a bounded scalar successor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4500000 in
/-- Reserve the common advance of the native later answer before the
bounded ordinary strip is selected. Its cofinal tail keeps its exact
working cuts and source estimates.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:46–77,95–158,223–241`. -/
theorem exists_preparedTerminalSuccessorClass
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paidFirst : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joinsFirst : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (S : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, S.Below (P.admission a)) (a : P.Answer) (R' : PacketRequest m n k b)
    (later : LaterRequestExtension (P.working a) R')
    (fit : OrdinaryRoomFits C ((P.working a).withRoom R'.ordinary) R')
    (O₁ : OrdinaryRoom n b) (lead : ℝ)
    (service : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let R := P.working a
    let H := P.windowHistoryStates first paidFirst joinsFirst S regime within below
    ∃ (a' : P.Answer) (shift : ℝ),
      let W := P.working a'
      0 ≤ shift ∧ W.backstep + lead ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
        OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
        W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∀ (extra : Fin m → ℝ), (∀ j, 0 < extra j) →
      ∀ (old : SelectedHistoryFamily H.availability 2 R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        WindowTrackedPath V near old.family strip box → box ⊆ O₁.larger →
        WindowTrackedFamily V near growth old.family old.evaluation →
        ClockValuesAtMost old.family.threshold 0 →
        (∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
          (old.family.test i).ordinary.value z ∈ R'.ordinary.larger) →
        ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (next : SelectedHistoryFamily H.availability 2 W),
          let index := fun q => q + N
          let tail := old.reindexCofinal index (tendsto_add_atTop_nat N)
          next.Exact ∧ next.StartFloor ∧ tail.Successor shift next ∧
          ExpressionsKept old.family next.family ∧
          (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase next.family ∧
          SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
          WindowTrackedPath V near next.family (strip.reindex index) box ∧
          WindowTrackedFamily V near growth next.family next.evaluation ∧
          (∀ i, (next.family.test i).geometry.sidePower =
            ((2 + (2 + p) / 2) / 2)) ∧
          (∀ i j, (next.family.test i).geometry.epsilon j ≤ (old.family.test (index i)).geometry.epsilon j) ∧
          (∀ i j, j ∉ R.retainedJoins → (next.family.test i).geometry.epsilon j ≤ extra j) ∧
          (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
            ((old.family.test (index i)).geometry.room sign j).domain) ∧ SelectedRateEstimates next growth ∧
          ∀ i, (next.history i : PreparedTrackedState near P).answer = a' := by
  dsimp only
  let R := P.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', paid, extension, joins, fits⟩ := P.later a Q (withPhase_later _ later)
  obtain ⟨large, fitted⟩ := fits (withPhase_fits _ fit)
  let W := P.working a'
  let admission := P.admission a'
  have back : W.backstep ≤ admission.backstep :=
    le_add_of_nonneg_right (P.reserve_nonnegative a')
  obtain ⟨bound, jet, taylor, capped⟩ := below a'
  have refines : R'.Refines W := (withPhase_refines R' _).trans paid.refines
  have word : [] ∈ W.derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  have admissionLater : R.backstep < admission.backstep := shorter.trans_le back
  let base : PacketRequest m n k b := { admission with jetOrder := max admission.jetOrder admission.taylorOrder, ordinary := O₁ }
  obtain ⟨_, _, serveBase⟩ := service bound base (max_le jet taylor) taylor capped
  obtain ⟨history, history0, serve⟩ := windowRaySamples_of_class S regime serveBase backgrounds
  let baseShift := history + 2 * admission.backstep + 4
  let shift := max baseShift (W.backstep + lead)
  have pastBase : baseShift ≤ shift := le_max_left _ _
  have pastLead : W.backstep + lead ≤ shift := le_max_right _ _
  refine ⟨a', shift, by dsimp [baseShift] at pastBase; linarith [admission.backstep_positive],
    pastLead, refines, extension,
    fitted, joins, paid.collar, ?_⟩
  intro extra extraPositive old strip box tracked compact held oldClock range p low high powers
  obtain ⟨N, index, B, seed, indices, geometry, _, geometryControls⟩ := tracked.later_on_tail_of_class_with_phase (W := admission)
    (O₁ := O₁) history0 (fun Q same smaller back =>
      serve Q same smaller tracked (by rw [back]; exact admissionLater) (by rw [same.ordinary]; exact compact))
    old.forward old.anchors_far held.angular
    (fun i => (old.evaluation i).flag) held.lifts low high powers (joins := R.retainedJoins) admissionLater
    (fun i j here => ((old.family.test i).join_epsilon_guard j).trans (extension.2.1 j here))
    extra extraPositive W (horizontalPhase_belowSide_of_reserved P a' word) (enter := 0)
    (fun i sign j z here _ => by
      have h := range i sign j z here
      rw [tracked.ordinary i, strip.test_value] at h
      exact large h) 0
  have indexEq : index = fun q => q + N := funext indices
  subst index
  let tail := old.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N)
  have tailHeld : WindowTrackedFamily V near growth tail.family tail.evaluation := held.reindex _
  let power := (2 + (2 + p) / 2) / 2
  have powerLow : 2 < power := by dsimp only [power]; linarith
  have powerHigh : power ≤ V.power := by dsimp only [power]; linarith
  obtain ⟨next, exact, floor, successor, expressions, clock, phase, receipts, clock0, nextStrip, nextHeld, controls, rooms, rates, stored⟩ :=
    selected_window_successor_at_admission P first paidFirst joinsFirst S regime within below a' tail tailHeld geometry powerLow powerHigh (shift := shift)
      (by simpa [baseShift] using pastBase)
      (by dsimp [baseShift] at pastBase; linarith [admission.backstep_positive, R.backstep_positive])
  have sameAngle i j : (next.family.test i).geometry.epsilon j = _ :=
    (congrFun (controls i).2.2 j).trans ((geometryControls i).1 j)
  refine ⟨N, next, exact, floor, successor, expressions, clock, phase, receipts, clock0 oldClock, nextStrip, nextHeld,
    fun i => (controls i).1, ?_, ?_, rooms, rates, stored⟩
  · intro i j
    rw [sameAngle i j]
    split_ifs
    · exact le_rfl
    · calc
        _ ≤ (old.family.test (i + N)).geometry.epsilon j / 2 :=
          (min_le_left _ _).trans (min_le_right _ _)
        _ ≤ _ := by linarith [(old.family.test (i + N)).geometry.epsilon_positive j]
  · intro i j new
    rw [sameAngle i j, if_neg new]
    exact min_le_right _ _

#print axioms exists_preparedTerminalSuccessorClass

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
