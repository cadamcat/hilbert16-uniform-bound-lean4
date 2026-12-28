import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedHistoryClass
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.TrackedLaterClass
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
/-! # The selected later answer and its estimates on a cofinal tail

Choose the later answer, ray history and common advance before the family.
Then select a cofinal tail and evaluate the actual successor on it.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀} {within : P.FirstRoomsIn S}

set_option maxHeartbeats 3500000 in
/-- The selected common shift and its working request can be used along any
tracked tail in the fixed intermediate room. Both the exact successor
and its numerical estimates are retained on that tail. -/
theorem exists_tracked_successor_class_beyond (a : P.answers.Answer) (R' : PacketRequest m n k b)
    (later : LaterRequestExtension (P.answers.working a) R')
    (fit : OrdinaryRoomFits C ((P.answers.working a).withRoom R'.ordinary) R')
    (O₁ : OrdinaryRoom n b) (lead : ℝ) :
    let R := P.answers.working a
    let H := P.trackedHistories S regime within
    ∃ (a' : P.answers.Answer) (shift : ℝ),
      let W := P.answers.working a'
      0 ≤ shift ∧ W.backstep + lead ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
        OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
        W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∀ (extra : Fin m → ℝ), (∀ j, 0 < extra j) →
      ∀ (old : SelectedHistoryFamily H.supply H.rate R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        Tracked V near old.family strip box → box ⊆ O₁.larger →
        TrackedFamily V near growth old.family old.evaluation →
        ClockValuesAtMost old.family.threshold 0 →
        (∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
          (old.family.test i).ordinary.value z ∈ R'.ordinary.larger) →
        ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (next : SelectedHistoryFamily H.supply H.rate W),
          let index := fun q => q + N
          let tail := old.reindexCofinal index (tendsto_add_atTop_nat N)
          next.Exact ∧ next.StartFloor ∧ tail.Successor shift next ∧
          ExpressionsKept old.family next.family ∧
          (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase next.family ∧ H.certified W next ∧
          SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
          Tracked V near next.family (strip.reindex index) box ∧
          TrackedFamily V near growth next.family next.evaluation ∧
          (∀ i, (next.family.test i).geometry.sidePower =
            ((2 + (2 + p) / 2) / 2)) ∧
          (∀ i j, (next.family.test i).geometry.epsilon j ≤ (old.family.test (index i)).geometry.epsilon j) ∧
          (∀ i j, j ∉ R.retainedJoins → (next.family.test i).geometry.epsilon j ≤ extra j) ∧
          (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
            ((old.family.test (index i)).geometry.room sign j).domain) ∧ SelectedRateEstimates next growth := by
  dsimp only
  let R := P.answers.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', paid, extension, joins, fits⟩ := P.answers.later a Q (withPhase_later _ later)
  obtain ⟨large, fitted⟩ := fits (withPhase_fits _ fit)
  let W := P.answers.working a'
  obtain ⟨bound, jet, taylor, below⟩ := within.2 a'
  have refines : R'.Refines W := (withPhase_refines R' _).trans paid.refines
  have word : [] ∈ W.derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  let base : PacketRequest m n k b := { W with jetOrder := max W.jetOrder W.taylorOrder, ordinary := O₁ }
  obtain ⟨history, history0, serve⟩ := Tracked.servesWithHistory_of_class (W := base)
    S regime bound (max_le jet taylor) taylor below
  let baseShift := history + 2 * W.backstep + 4
  let shift := max baseShift (W.backstep + lead)
  have pastBase : baseShift ≤ shift := le_max_left _ _
  have pastLead : W.backstep + lead ≤ shift := le_max_right _ _
  refine ⟨a', shift, by dsimp [baseShift] at pastBase; linarith [W.backstep_positive],
    pastLead, refines, extension,
    fitted, joins, paid.collar, ?_⟩
  intro extra extraPositive old strip box tracked compact held oldClock range p low high powers
  obtain ⟨N, index, B, seed, indices, geometry, _, geometryControls⟩ := tracked.later_on_tail_of_class
    compact history0 serve old.forward old.anchors_far held.angular
    (fun i => (old.evaluation i).flag) held.lifts low high powers (joins := R.retainedJoins) shorter
    (fun i j here => ((old.family.test i).join_epsilon_guard j).trans (extension.2.1 j here))
    extra extraPositive P.answers a' word (ControlFit.of_refines W.refines_refl) Subset.rfl (enter := 0)
    (fun i sign j z here _ => by
      have h := range i sign j z here
      rw [tracked.ordinary i, strip.test_value] at h
      exact large h) 0
  have indexEq : index = fun q => q + N := funext indices
  subst index
  let tail := old.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N)
  have tailHeld : TrackedFamily V near growth tail.family tail.evaluation := held.reindex _
  let power := (2 + (2 + p) / 2) / 2
  have powerLow : 2 < power := by dsimp only [power]; linarith
  have powerHigh : power ≤ V.power := by dsimp only [power]; linarith
  obtain ⟨next, exact, floor, successor, expressions, clock, phase, certified, receipts, clock0, nextStrip, nextHeld, controls, rooms, rates⟩ :=
    selected_successor_on_later_tests a' tail tailHeld geometry powerLow powerHigh (shift := shift)
      (by simpa [baseShift] using pastBase)
      (by dsimp [baseShift] at pastBase; linarith [W.backstep_positive, R.backstep_positive])
      oldClock
  have sameAngle i j : (next.family.test i).geometry.epsilon j = _ :=
    (congrFun (controls i).2.2 j).trans ((geometryControls i).1 j)
  refine ⟨N, next, exact, floor, successor, expressions, clock, phase, certified, receipts, clock0, nextStrip, nextHeld,
    fun i => (controls i).1, ?_, ?_, rooms, rates⟩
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

set_option maxHeartbeats 3500000 in
/-- The selected common shift and its working request can be used along any
tracked tail in the fixed intermediate room. Both the exact successor
and its numerical estimates are retained on that tail. -/
theorem exists_tracked_successor_class_on_rates (a : P.answers.Answer) (R' : PacketRequest m n k b)
    (later : LaterRequestExtension (P.answers.working a) R')
    (fit : OrdinaryRoomFits C ((P.answers.working a).withRoom R'.ordinary) R')
    (O₁ : OrdinaryRoom n b) :
    let R := P.answers.working a
    let H := P.trackedHistories S regime within
    ∃ (a' : P.answers.Answer) (shift : ℝ),
      let W := P.answers.working a'
      0 ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
        OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
        W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∀ (extra : Fin m → ℝ), (∀ j, 0 < extra j) →
      ∀ (old : SelectedHistoryFamily H.supply H.rate R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        Tracked V near old.family strip box → box ⊆ O₁.larger →
        TrackedFamily V near growth old.family old.evaluation →
        ClockValuesAtMost old.family.threshold 0 →
        (∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
          (old.family.test i).ordinary.value z ∈ R'.ordinary.larger) →
        ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (next : SelectedHistoryFamily H.supply H.rate W),
          let index := fun q => q + N
          let tail := old.reindexCofinal index (tendsto_add_atTop_nat N)
          next.Exact ∧ next.StartFloor ∧ tail.Successor shift next ∧
          ExpressionsKept old.family next.family ∧
          (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase next.family ∧ H.certified W next ∧
          SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
          Tracked V near next.family (strip.reindex index) box ∧
          TrackedFamily V near growth next.family next.evaluation ∧
          (∀ i, (next.family.test i).geometry.sidePower =
            ((2 + (2 + p) / 2) / 2)) ∧
          (∀ i j, (next.family.test i).geometry.epsilon j ≤ (old.family.test (index i)).geometry.epsilon j) ∧
          (∀ i j, j ∉ R.retainedJoins → (next.family.test i).geometry.epsilon j ≤ extra j) ∧
          (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
            ((old.family.test (index i)).geometry.room sign j).domain) ∧ SelectedRateEstimates next growth := by
  obtain ⟨a', shift, shift0, _, refines, extension, fitted, joins, collar, serve⟩ :=
    exists_tracked_successor_class_beyond (within := within) a R' later fit O₁ 0
  exact ⟨a', shift, shift0, refines, extension, fitted, joins, collar, serve⟩

set_option maxHeartbeats 3500000 in
/-- The selected common shift and its working request can be used along any
tracked tail in the fixed intermediate room. Both the exact successor
and its numerical estimates are retained on that tail. -/
theorem exists_tracked_successor_class (a : P.answers.Answer) (R' : PacketRequest m n k b)
    (later : LaterRequestExtension (P.answers.working a) R')
    (fit : OrdinaryRoomFits C ((P.answers.working a).withRoom R'.ordinary) R')
    (O₁ : OrdinaryRoom n b) :
    let R := P.answers.working a
    let H := P.trackedHistories S regime within
    ∃ (a' : P.answers.Answer) (shift : ℝ),
      let W := P.answers.working a'
      0 ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
        OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
        W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∀ (extra : Fin m → ℝ), (∀ j, 0 < extra j) →
      ∀ (old : SelectedHistoryFamily H.supply H.rate R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        Tracked V near old.family strip box → box ⊆ O₁.larger →
        TrackedFamily V near growth old.family old.evaluation →
        ClockValuesAtMost old.family.threshold 0 →
        (∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
          (old.family.test i).ordinary.value z ∈ R'.ordinary.larger) →
        ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (next : SelectedHistoryFamily H.supply H.rate W),
          let index := fun q => q + N
          let tail := old.reindexCofinal index (tendsto_add_atTop_nat N)
          next.Exact ∧ next.StartFloor ∧ tail.Successor shift next ∧
          ExpressionsKept old.family next.family ∧
          (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase next.family ∧ H.certified W next ∧
          SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
          Tracked V near next.family (strip.reindex index) box ∧
          TrackedFamily V near growth next.family next.evaluation ∧
          (∀ i, (next.family.test i).geometry.sidePower =
            ((2 + (2 + p) / 2) / 2)) ∧
          (∀ i j, (next.family.test i).geometry.epsilon j ≤ (old.family.test (index i)).geometry.epsilon j) ∧
          (∀ i j, j ∉ R.retainedJoins → (next.family.test i).geometry.epsilon j ≤ extra j) ∧
          (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
            ((old.family.test (index i)).geometry.room sign j).domain) := by
  dsimp only
  obtain ⟨a', shift, shift0, refines, extension, fitted, joins, collar, serve⟩ :=
    exists_tracked_successor_class_on_rates (within := within) a R' later fit O₁
  refine ⟨a', shift, shift0, refines, extension, fitted, joins, collar, ?_⟩
  intro extra positive old strip box tracked compact held clock range power low high powers
  obtain ⟨N, next, exact, floor, successor, expressions, listedClock, phase, certified, receipts,
    clock0, strip', held', power', angles, caps, rooms, _⟩ :=
    serve extra positive old strip box tracked compact held clock range power low high powers
  exact ⟨N, next, exact, floor, successor, expressions, listedClock, phase, certified, receipts,
    clock0, strip', held', power', angles, caps, rooms⟩

#print axioms exists_tracked_successor_class_on_rates
#print axioms exists_tracked_successor_class

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
