import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowLaterAtPower
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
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
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
/-! # The common rate and contours of a later admitted answer

Both precision bounds are read on the literal restriction. The earlier
admission pays the larger backstep in the finite family advance.
Source: 03-separation.tex:91–112,142–172,1211–1287;
04-calculus.tex:42–77,95–158,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- Select the numerical reply with its physical charges at the exact later request. -/
def PreparedScalarAnswers.PreciseLaterAtWithCharges {carrier : FamilyCarrier C}
    {Out : PacketCore Tag F n b}
    (P : PreparedScalarAnswers carrier Out growth) (a : P.Answer)
    (R' : PacketRequest m n k b) (eps extra : Fin m → ℝ) (charge : PacketAtom Out → ℝ) : Prop :=
  let R := P.working a
  let Q := withPhase R' (R.backstep + 1)
  ∃ (a' : P.Answer) (source join : ℝ),
    let W := P.working a'
    let angles j := if j ∈ R.retainedJoins then eps j
      else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
    PaysFiniteRequest Q W ∧ LaterRequestExtension R W ∧ W.retainedJoins = R'.retainedJoins ∧
      R'.ordinary.larger ⊆ W.ordinary.larger ∧ OrdinaryRoomFits Out (R.withRoom R'.ordinary) W ∧
      0 ≤ source ∧ 0 < join ∧ P.PreciseAtWithCharges a' angles source join charge

/-- The selected successor and its physical charges use one literal family. -/
def PreparedScalarAnswers.PreciseSuccessorClassWithCharges (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (A : PacketAvailability C plan) (rate : ℝ)
    (a : P.Answer) (R' : PacketRequest m n k b) (O₁ : OrdinaryRoom n b)
    (side lead : ℝ) (eps extra : Fin m → ℝ) (near : Set (ComplexSpace n)) (charge : PacketAtom C → ℝ) : Prop :=
  let R := P.working a
  ∃ (a' : P.Answer) (shift weight source join : ℝ),
    let W := P.working a'
    0 ≤ shift ∧ W.backstep + lead ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
      W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
    0 ≤ source ∧ 0 < join ∧
    ∀ (old : SelectedHistoryFamily A rate R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
      (∀ i j, (old.family.test i).geometry.epsilon j = eps j) →
      (∀ i, (old.family.test i).geometry.sideWeight ≤ side) →
      WindowTrackedPath V near old.family strip box → box ⊆ O₁.larger →
      WindowTrackedFamily V near growth old.family old.evaluation →
      ClockValuesAtMost old.family.threshold 0 →
      (∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
        (old.family.test i).ordinary.value z ∈ R'.ordinary.larger) →
      ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (next : SelectedHistoryFamily A rate W),
        let index := fun q => q + N
        let tail := old.reindexCofinal index (tendsto_add_atTop_nat N)
        next.Exact ∧ next.StartFloor ∧ tail.Successor shift next ∧
        ExpressionsKept old.family next.family ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformGoodContourPhase next.family ∧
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
          ((old.family.test (index i)).geometry.room sign j).domain) ∧ SelectedRateEstimates next growth ∧
        HasAtomSourceCharge next.bounds.toUniformPacketBounds charge

/-- At the given successor answer, its marked family retains the prescribed
source charges and contour. -/
def PreparedScalarAnswers.PreciseSuccessorOnWithCharges (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (A : PacketAvailability C plan) (rate : ℝ)
    (a a' : P.Answer) (R' : PacketRequest m n k b) (O₁ : OrdinaryRoom n b)
    (side lead source join : ℝ) (eps extra : Fin m → ℝ) (near : Set (ComplexSpace n)) (charge : PacketAtom C → ℝ) : Prop :=
  let R := P.working a
  ∃ (shift weight : ℝ),
    let W := P.working a'
    0 ≤ shift ∧ W.backstep + lead ≤ shift ∧ R'.Refines W ∧ LaterRequestExtension R W ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) W ∧
      W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
    0 ≤ source ∧ 0 < join ∧
    ∀ (old : SelectedHistoryFamily A rate R) (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
      (∀ i j, (old.family.test i).geometry.epsilon j = eps j) →
      (∀ i, (old.family.test i).geometry.sideWeight ≤ side) →
      WindowTrackedPath V near old.family strip box → box ⊆ O₁.larger →
      WindowTrackedFamily V near growth old.family old.evaluation →
      ClockValuesAtMost old.family.threshold 0 →
      (∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
        (old.family.test i).ordinary.value z ∈ R'.ordinary.larger) →
      ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (next : SelectedHistoryFamily A rate W),
        let index := fun q => q + N
        let tail := old.reindexCofinal index (tendsto_add_atTop_nat N)
        next.Exact ∧ next.StartFloor ∧ tail.Successor shift next ∧
        ExpressionsKept old.family next.family ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformGoodContourPhase next.family ∧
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
          ((old.family.test (index i)).geometry.room sign j).domain) ∧ SelectedRateEstimates next growth ∧
        HasAtomSourceCharge next.bounds.toUniformPacketBounds charge

theorem PreparedScalarAnswers.PreciseSuccessorClassWithCharges.transport
    {P : PreparedScalarAnswers V.carrier C growth}
    {plan plan' : ∀ R, PlannedPacketRequest C R} {A : PacketAvailability C plan} {A' : PacketAvailability C plan'}
    {rate rate' : ℝ} {a : P.Answer} {R' : PacketRequest m n k b} {O₁ : OrdinaryRoom n b}
    {side lead : ℝ} {eps extra : Fin m → ℝ}
    {charge : PacketAtom C → ℝ} (planEq : plan = plan') (supplyEq : HEq A A') (rateEq : rate = rate') :
    P.PreciseSuccessorClassWithCharges A rate a R' O₁ side lead eps extra near charge →
      P.PreciseSuccessorClassWithCharges A' rate' a R' O₁ side lead eps extra near charge := by
  subst plan'
  subst rate'
  have same := eq_of_heq supplyEq
  subst A'
  exact id

set_option maxHeartbeats 5500000 in
/-- Serve the specified later answer with its charges and actual contour. -/
theorem exists_preparedPreciseSuccessorOnWithCharges
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paidFirst : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joinsFirst : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (S : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, S.Below (P.admission a)) (a a' : P.Answer) (R' : PacketRequest m n k b)
    (O₁ : OrdinaryRoom n b) (side lead source join : ℝ) (eps extra : Fin m → ℝ)
    (epsPositive : ∀ j, 0 < eps j) (extraPositive : ∀ j, 0 < extra j)
    (held : ∀ j ∈ (P.working a).retainedJoins, eps j ≤ (P.working a).maximumJoinEpsilon j)
    {charge : PacketAtom C → ℝ}
    (paid : PaysFiniteRequest (withPhase R' ((P.working a).backstep + 1)) (P.working a'))
    (extension : LaterRequestExtension (P.working a) (P.working a'))
    (joins : (P.working a').retainedJoins = R'.retainedJoins)
    (large : R'.ordinary.larger ⊆ (P.working a').ordinary.larger)
    (fitted : OrdinaryRoomFits C ((P.working a).withRoom R'.ordinary) (P.working a'))
    (source0 : 0 ≤ source) (join0 : 0 < join)
    (precise : P.PreciseAtWithCharges a'
      (fun j => if j ∈ (P.working a).retainedJoins then eps j
        else min (min ((P.working a').maximumJoinEpsilon j) (eps j / 2)) (extra j))
      source join charge)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let R := P.working a
    let H := P.windowHistoryStates first paidFirst joinsFirst S regime within below
    P.PreciseSuccessorOnWithCharges H.availability 2 a a' R' O₁ side lead source join eps extra near charge := by
  unfold PreparedScalarAnswers.PreciseSuccessorOnWithCharges
  dsimp only
  let R := P.working a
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
  let base : PacketRequest m n k b :=
    { admission with jetOrder := max admission.jetOrder admission.taylorOrder, ordinary := O₁ }
  obtain ⟨_, _, history, history0, serve⟩ := window bound base (max_le jet taylor) taylor capped
  let served := windowSuccessorContourRequest admission O₁ R.retainedJoins side eps extra epsPositive extraPositive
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
  let baseShift := rayGap + 2 * admission.backstep + 4
  let shift := max baseShift (W.backstep + lead)
  have pay : baseShift ≤ shift := le_max_left _ _
  refine ⟨shift, weight, by dsimp [baseShift] at pay; linarith [W.backstep_positive],
    le_max_right _ _, refines, extension, fitted, joins, paid.collar, source0, join0, ?_⟩
  intro old strip box angles sideBound tracked compact heldFamily oldClock range p low high powers
  obtain ⟨far, common, rays, weightBound⟩ :=
    windowRoomRays_of_explicitAtWithSide S.neighbourhood history0 servesAt backgrounds V.room regime
      old.family admissionLater tracked.explicit strip box tracked.compact tracked.inside compact tracked.range tracked.slow
  have samples := tracked.samples_of_raysWithSide rayGap0 common rays weightBound
  obtain ⟨N, index, B, seed, indices, geometry, _, geometryControls⟩ :=
    tracked.later_on_tail_atWeight_via_phase (W := admission) rayGap0 epsPositive extraPositive angles sideBound samples
      old.forward old.anchors_far (fun i => (old.evaluation i).flag) heldFamily.lifts low high powers admissionLater
      (fun i j here => (angles i j).trans_le (keptAngle j here))
      W (horizontalPhase_belowSide_of_reserved P a' word) (enter := 0)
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
  obtain ⟨next, exact, floor, successor, expressions, clock, phase, receipts, clock0, nextStrip, nextHeld,
    controls, rooms, rates, _, sourceLow, joinLow, charges⟩ :=
    selected_window_successor_at_admission_with_charges P first paidFirst joinsFirst S regime within below a'
      tail tailHeld geometry low high (shift := shift)
      (by simpa only [max_self, zero_add, baseShift] using pay)
      (by dsimp only [baseShift] at pay; linarith [admission.backstep_positive, R.backstep_positive])
      anglesB precise
  have sameAngle i j : (next.family.test i).geometry.epsilon j =
      if j ∈ R.retainedJoins then eps j else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j) := by
    rw [congrFun (controls i).2.2 j, (geometryControls i).1 j, angles (i + N) j]
    rfl
  exact ⟨N, next, exact, floor, successor, expressions, clock, phase.1, receipts, ⟨sourceLow, joinLow⟩, clock0 oldClock,
    nextStrip, nextHeld, fun i => (controls i).1, sameAngle, fun i => ((controls i).2.1).trans (geometryControls i).2, rooms, rates, charges⟩

set_option maxHeartbeats 5500000 in
/-- Choose the exact later answer and read its prescribed physical charges. -/
theorem exists_preparedPreciseSuccessorClassWithCharges
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paidFirst : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joinsFirst : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (S : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, S.Below (P.admission a)) (a : P.Answer) (R' : PacketRequest m n k b)
    (O₁ : OrdinaryRoom n b) (side lead : ℝ) (eps extra : Fin m → ℝ)
    (epsPositive : ∀ j, 0 < eps j) (extraPositive : ∀ j, 0 < extra j)
    (held : ∀ j ∈ (P.working a).retainedJoins, eps j ≤ (P.working a).maximumJoinEpsilon j)
    {charge : PacketAtom C → ℝ} (prepare : P.PreciseLaterAtWithCharges a R' eps extra charge)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let R := P.working a
    let H := P.windowHistoryStates first paidFirst joinsFirst S regime within below
    P.PreciseSuccessorClassWithCharges H.availability 2 a R' O₁ side lead eps extra near charge := by
  dsimp only
  obtain ⟨a', source, join, paid, extension, joins, large, fitted, source0, join0, precise⟩ := prepare
  obtain ⟨shift, weight, serve⟩ := exists_preparedPreciseSuccessorOnWithCharges P first paidFirst joinsFirst
    S regime within below a a' R' O₁ side lead source join eps extra epsPositive extraPositive held paid extension
    joins large fitted source0 join0 precise window backgrounds
  exact ⟨a', shift, weight, source, join, serve⟩

#print axioms exists_preparedPreciseSuccessorClassWithCharges

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
