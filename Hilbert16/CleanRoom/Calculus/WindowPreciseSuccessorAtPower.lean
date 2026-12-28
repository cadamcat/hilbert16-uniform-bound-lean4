import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistoryClass
import Hilbert16.CleanRoom.Calculus.PreparedWindowLaterAtPower
import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorReplyAtPower
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorClass
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowLaterAtWeight
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowRoomRaysWithSide
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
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
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared precise successor of a bounded strip

The later answer fixes the selected angles, the upper side bound,
the working advance, and both numerical precisions before the family.
Source: 03-separation.tex:91–112,142–147,191–205; 04-calculus.tex:34–77. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀} {within : P.FirstRoomsIn S}


set_option maxHeartbeats 5500000 in
theorem exists_window_successor_on_precise_answer_atPower (a : P.answers.Answer) (R' : PacketRequest m n k b)
    (O₁ : OrdinaryRoom n b) (side lead : ℝ) (eps extra : Fin m → ℝ)
    (epsPositive : ∀ j, 0 < eps j) (extraPositive : ∀ j, 0 < extra j)
    (held : ∀ j ∈ (P.answers.working a).retainedJoins, eps j ≤ (P.answers.working a).maximumJoinEpsilon j)
    (prepare : P.answers.PreciseLaterAt a R' eps extra)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let R := P.answers.working a
    let H := P.windowTrackedHistories S regime within
    ∃ (a' : P.answers.Answer) (shift weight source join : ℝ),
      let W := P.answers.working a'
      0 ≤ shift ∧ W.backstep + lead ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
        OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
        W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      0 < source ∧ 0 < join ∧
      ∀ (old : SelectedHistoryFamily H.supply H.rate R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        (∀ i j, (old.family.test i).geometry.epsilon j = eps j) →
        (∀ i, (old.family.test i).geometry.sideWeight ≤ side) →
        WindowTrackedPath V near old.family strip box → box ⊆ O₁.larger →
        WindowTrackedFamily V near growth old.family old.evaluation →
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
          UniformGoodContourPhase next.family ∧ H.certified W next ∧
          SelectedReplyEstimates next ∧ (source ≤ next.bounds.sourcePrecision ∧ join ≤ next.bounds.joinPrecision) ∧
          ClockValuesAtMost next.family.threshold 0 ∧
          WindowTrackedPath V near next.family (strip.reindex index) box ∧
          WindowTrackedFamily V near growth next.family next.evaluation ∧
          (∀ i, (next.family.test i).geometry.sidePower =
            p) ∧
          (∀ i j, (next.family.test i).geometry.epsilon j =
            if j ∈ R.retainedJoins then eps j
            else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)) ∧
          (∀ i, (next.family.test i).geometry.sideWeight = weight) ∧
          (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
            ((old.family.test (index i)).geometry.room sign j).domain) ∧ SelectedRateEstimates next growth := by
  dsimp only
  let R := P.answers.working a
  obtain ⟨a', source, join, paid, extension, joins, large, fitted, source0, join0, precise⟩ := prepare
  let W := P.answers.working a'
  obtain ⟨bound, jet, taylor, below⟩ := within.2 a'
  have refines : R'.Refines W := (withPhase_refines R' _).trans paid.refines
  have word : [] ∈ W.derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  let base : PacketRequest m n k b := { W with jetOrder := max W.jetOrder W.taylorOrder, ordinary := O₁ }
  obtain ⟨_, _, history, history0, serve⟩ := window bound base (max_le jet taylor) taylor below
  let served := windowSuccessorContourRequest W O₁ R.retainedJoins side eps extra epsPositive extraPositive
  have keptAngle j (here : j ∈ R.retainedJoins) : eps j ≤ W.maximumJoinEpsilon j :=
    (held j here).trans (extension.2.1 j here)
  have smaller j : served.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j := by
    change (if j ∈ R.retainedJoins then eps j else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)) ≤ _
    split
    · next here => exact keptAngle j here
    · exact (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨weight, servesAt⟩ := serve served
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ smaller
  let rayGap := history + 1 + 1
  have rayGap0 : 0 ≤ rayGap := by dsimp [rayGap]; linarith
  let baseShift := rayGap + 2 * W.backstep + 4
  let shift := max baseShift (W.backstep + lead)
  have pay : baseShift ≤ shift := le_max_left _ _
  refine ⟨a', shift, weight, source, join, by dsimp [baseShift] at pay; linarith [W.backstep_positive],
    le_max_right _ _, refines, extension, fitted, joins, paid.collar, source0, join0, ?_⟩
  intro old strip box angles sideBound tracked compact heldFamily oldClock range p low high powers
  obtain ⟨far, common, rays, weightBound⟩ :=
    windowRoomRays_of_explicitAtWithSide S.neighbourhood history0 servesAt backgrounds V.room regime
      old.family shorter tracked.explicit strip box tracked.compact tracked.inside compact tracked.range tracked.slow
  have samples := tracked.samples_of_raysWithSide rayGap0 common rays weightBound
  obtain ⟨N, index, B, seed, indices, geometry, _, geometryControls⟩ :=
    tracked.later_on_tail_atWeight_atPower (W := W) rayGap0 epsPositive extraPositive angles sideBound samples
      old.forward old.anchors_far (fun i => (old.evaluation i).flag) heldFamily.lifts low high powers shorter
      (fun i j here => (angles i j).trans_le (keptAngle j here))
      P.answers a' word (ControlFit.of_refines W.refines_refl) Subset.rfl (enter := 0)
      (fun i sign j z here _ => by
        have h := range i sign j z here
        rw [tracked.ordinary i, strip.test_value] at h
        exact large h) 0
  have indexEq : index = fun q => q + N := funext indices
  subst index
  let tail := old.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N)
  have tailHeld : WindowTrackedFamily V near growth tail.family tail.evaluation := heldFamily.reindex _
  have anglesB (i : ℕ) : (B.test i).geometry.epsilon = served.maximumJoinEpsilon := by
    funext j
    rw [(geometryControls i).1 j, angles (i + N) j]
    rfl
  obtain ⟨next, exact, floor, successor, expressions, clock, phase, certified, receipts, precision, clock0, nextStrip, nextHeld, controls, rooms, rates⟩ :=
    selected_window_successor_on_later_tests_withPrecision_atPower a' tail tailHeld geometry low high (shift := shift)
      (by simpa only [max_self, zero_add, baseShift] using pay)
      (by dsimp only [baseShift] at pay; linarith [W.backstep_positive, R.backstep_positive])
      (fun A angular carried anglesA flags => precise A angular carried (fun i => (anglesA i).trans (anglesB i)) flags)
  have sameAngle i j : (next.family.test i).geometry.epsilon j =
      if j ∈ R.retainedJoins then eps j else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j) := by
    rw [congrFun (controls i).2.2 j, (geometryControls i).1 j, angles (i + N) j]
  exact ⟨N, next, exact, floor, successor, expressions, clock, phase, certified, receipts, precision, clock0 oldClock,
    nextStrip, nextHeld, fun i => (controls i).1, sameAngle, fun i => ((controls i).2.1).trans (geometryControls i).2, rooms, rates⟩

#print axioms exists_window_successor_on_precise_answer_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
