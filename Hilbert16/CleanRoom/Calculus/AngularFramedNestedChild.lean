import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularNestedChildReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPrescribedWindowRays
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.Separation.SuccessorFamilies
/-! # A nested successor in the selected datum

The scalar reply, the later marked paths and their prescribed angular
bounds belong to the availability of the datum of the word.
Source: 03-separation.tex:91–112,142–172,1211–1287,1335–1392;
04-calculus.tex:42–77,223–241,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The selected answer serves at a fixed delay, side weight and contour
vector on the literal old paths of its availability. -/
def PreparedWindowWordFrame.NestedPrescribedSuccessors (P : PreparedWindowWordFrame C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (available : PacketAvailability C plan) (rate : ℝ)
    (a : P.answers.Answer) (angle : Fin m → ℝ) (shift weight power : ℝ)
    (source join : ℝ) (charge : PacketAtom C → ℝ) : Prop :=
  let W := P.answers.working a
  ∀ {R : PacketRequest m n k b}, R.backstep < (P.answers.admission a).backstep →
    ∀ (old : SelectedHistoryFamily available rate R) {O : StripTests n b ℕ} {box : Set (ComplexSpace n)},
      WindowTrackedFamily P.chart P.near growth old.family old.evaluation →
      WindowTrackedPath P.chart P.near old.family O box → box ⊆ (P.answers.admission a).ordinary.larger →
      (∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins) →
      (∀ i j, j ∈ R.retainedJoins → angle j = (old.family.test i).geometry.epsilon j) →
      (∀ i j, j ∉ R.retainedJoins → 2 * angle j ≤ (old.family.test i).geometry.epsilon j) →
      (∀ i, (old.family.test i).geometry.sideWeight + 1 ≤ weight) →
      (∀ i, power ≤ (old.family.test i).geometry.sidePower) →
      ClockValuesAtMost old.family.threshold 0 →
      ∃ (N : ℕ) (next : SelectedHistoryFamily available rate W),
        let idx (i : ℕ) := i + N
        next.Exact ∧ (old.reindexCofinal idx (tendsto_add_atTop_nat N)).Successor shift next ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) ∧
        ExpressionsKept old.family next.family ∧ UniformGoodContourPhase next.family ∧
        SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
        WindowTrackedPath P.chart P.near next.family (O.reindex idx) box ∧
        WindowTrackedFamily P.chart P.near growth next.family next.evaluation ∧
        SelectedRateEstimates next growth ∧
        (∀ i, (next.family.test i).geometry.sidePower = power ∧ (next.family.test i).geometry.sideWeight = weight ∧
          (next.family.test i).geometry.epsilon = angle) ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        source ≤ next.bounds.sourcePrecision ∧ join ≤ next.bounds.joinPrecision ∧
        HasAtomSourceCharge next.bounds.toUniformPacketBounds charge

private theorem PreparedWindowWordFrame.NestedPrescribedSuccessors.transport (P : PreparedWindowWordFrame C growth)
    {plan plan' : ∀ R, PlannedPacketRequest C R} {A : PacketAvailability C plan} {A' : PacketAvailability C plan'}
    {rate rate' : ℝ} (planEq : plan = plan') (supplyEq : HEq A A') (rateEq : rate = rate')
    {a : P.answers.Answer} {angle : Fin m → ℝ} {shift weight power source join : ℝ} {charge : PacketAtom C → ℝ} :
    PreparedWindowWordFrame.NestedPrescribedSuccessors P A rate a angle shift weight power source join charge →
    PreparedWindowWordFrame.NestedPrescribedSuccessors P A' rate' a angle shift weight power source join charge := by
  subst plan'
  subst rate'
  have same := eq_of_heq supplyEq
  subst A'
  exact id

/-- The actual answer supplies its charged successor on the selected
word's datum, with one advance serving every family through the request. -/
theorem PreparedWindowWordFrame.exists_nestedPrescribedSuccessors (P : PreparedWindowWordFrame C growth)
    (a : P.answers.Answer) (word : [] ∈ (P.answers.working a).derivatives)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (below : ∀ j, angle j ≤ (P.answers.admission a).maximumJoinEpsilon j)
    (lead power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {source join : ℝ} {charge : PacketAtom C → ℝ}
    (precise : P.answers.PreciseAtWithCharges a angle source join charge) :
    ∃ shift weight : ℝ, 0 ≤ shift ∧ (P.answers.working a).backstep + lead ≤ shift ∧ sideFloor ≤ weight ∧
      PreparedWindowWordFrame.NestedPrescribedSuccessors P P.datum.pathSupply P.datum.uniform_forward_anchors.rateConstant
        a angle shift weight power source join charge := by
  obtain ⟨history, weight, history0, side, serve⟩ :=
    PreparedWindowWordFrame.raySamples_atVector_withSideFloor P a angle sideFloor angle0 below
  let shift := max (history + 2 * (P.answers.admission a).backstep + 3) ((P.answers.working a).backstep + lead)
  have delay : history + 2 * (P.answers.admission a).backstep + 3 ≤ shift := le_max_left _ _
  have nonneg : 0 ≤ shift := by linarith [(P.answers.admission a).backstep_positive]
  refine ⟨shift, weight, nonneg, le_max_right _ _, side, ?_⟩
  apply PreparedWindowWordFrame.NestedPrescribedSuccessors.transport P P.planEq P.supplyEq P.rateEq.symm
  intro R shorter old O box held tracked fits closed kept narrow margin powerOld clock
  obtain ⟨N, next, exact, _, successor, rooms, expressions, phase, estimates, clockNext, path, evaluated,
    rates, _, actual, listed, sourceLow, joinLow, charges⟩ :=
    selected_window_successor_on_nested_vector P.answers P.first P.paid P.joins P.service P.regime P.within P.below
      a word old held tracked closed angle angle0 kept history0 low high narrow margin powerOld (serve shorter fits tracked) precise delay
  exact ⟨N, next, exact, successor, rooms, expressions, phase, estimates, clockNext clock, path, evaluated, rates,
    actual, listed, sourceLow, joinLow, charges⟩

/-- The selected answer serves at a fixed delay, side weight and contour
vector on the literal old paths of its availability. -/
def NestedPrescribedCutoffSuccessorsWithRecords (V : ServedChart C) (near : Set (ComplexSpace n))
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (available : PacketAvailability C plan) (rate : ℝ)
    (a : P.Answer) (angle : Fin m → ℝ) (shift weight power : ℝ)
    (source join : ℝ)
    (prior : ∀ {R}, SelectedHistoryFamily available rate R → Prop)
    (record : SelectedHistoryFamily available rate (P.working a) → Prop) : Prop :=
  let W := P.working a
  ∀ {R : PacketRequest m n k b}, R.backstep < (P.admission a).backstep →
    ∀ (old : SelectedHistoryFamily available rate R) {O : StripTests n b ℕ} {box : Set (ComplexSpace n)},
      prior old →
      WindowTrackedFamily V near growth old.family old.evaluation →
      WindowTrackedPath V near old.family O box → box ⊆ (P.admission a).ordinary.larger →
      (∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins) →
      (∀ i j, j ∈ R.retainedJoins → angle j = (old.family.test i).geometry.epsilon j) →
      (∀ i j, j ∉ R.retainedJoins → 2 * angle j ≤ (old.family.test i).geometry.epsilon j) →
      (∀ i, (old.family.test i).geometry.sideWeight + 1 ≤ weight) →
      (∀ i, power ≤ (old.family.test i).geometry.sidePower) →
      ClockValuesAtMost old.family.threshold 0 →
      ∃ (N : ℕ) (next : SelectedHistoryFamily available rate W),
        let idx (i : ℕ) := i + N
        next.Exact ∧ (old.reindexCofinal idx (tendsto_add_atTop_nat N)).Successor shift next ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) ∧
        ExpressionsKept old.family next.family ∧ UniformGoodContourPhase next.family ∧
        SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
        WindowTrackedPath V near next.family (O.reindex idx) box ∧
        WindowTrackedFamily V near growth next.family next.evaluation ∧
        SelectedRateEstimates next growth ∧
        (∀ i, (next.family.test i).geometry.sidePower = power ∧ (next.family.test i).geometry.sideWeight = weight ∧
          (next.family.test i).geometry.epsilon = angle) ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        source ≤ next.bounds.sourcePrecision ∧ join ≤ next.bounds.joinPrecision ∧
        (∀ q : PacketSourceIndex next.bounds.toUniformPacketBounds, q.term.mechanism.joinIndex = none) ∧ record next

/-- A selected answer supplies its numerical continuation on the
datum's recorded histories at every admissible contour vector. -/
def RecordedCutoffContinuation (V : ServedChart C) (near : Set (ComplexSpace n))
    (D : PacketData C) (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer) : Prop :=
  ∀ (angle : Fin m → ℝ), (∀ j, 0 < angle j) → (∀ j, angle j ≤ (P.admission a).maximumJoinEpsilon j) →
    ∀ lead power sideFloor : ℝ, 2 < power → power ≤ V.power → P.PreciseAtWithCutoffs a angle 0 0 →
    ∃ shift weight : ℝ, 0 ≤ shift ∧ (P.working a).backstep + lead ≤ shift ∧ sideFloor ≤ weight ∧
      NestedPrescribedCutoffSuccessorsWithRecords V near P D.pathSupply D.uniform_forward_anchors.rateConstant
        a angle shift weight power 0 0 (fun {R} S => D.uniform_forward_anchors.certified R S)
        (D.uniform_forward_anchors.certified (P.working a))

/-- Certification is preserved when a tracked selected family is
restricted to a cofinal tail. -/
def TrackedCertificatesOnTails (V : ServedChart C) (near : Set (ComplexSpace n))
    (D : PacketData C) (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∀ {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R),
    D.uniform_forward_anchors.certified R S → WindowTrackedFamily V near growth S.family S.evaluation →
    ∀ N : ℕ, D.uniform_forward_anchors.certified R
      (S.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N))

/-- The selected numeric successor without an additional history receipt. -/
def NestedPrescribedCutoffSuccessorsOn (V : ServedChart C) (near : Set (ComplexSpace n))
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (available : PacketAvailability C plan) (rate : ℝ)
    (a : P.Answer) (angle : Fin m → ℝ) (shift weight power : ℝ)
    (source join : ℝ) : Prop :=
  let W := P.working a
  ∀ {R : PacketRequest m n k b}, R.backstep < (P.admission a).backstep →
    ∀ (old : SelectedHistoryFamily available rate R) {O : StripTests n b ℕ} {box : Set (ComplexSpace n)},
      WindowTrackedFamily V near growth old.family old.evaluation →
      WindowTrackedPath V near old.family O box → box ⊆ (P.admission a).ordinary.larger →
      (∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins) →
      (∀ i j, j ∈ R.retainedJoins → angle j = (old.family.test i).geometry.epsilon j) →
      (∀ i j, j ∉ R.retainedJoins → 2 * angle j ≤ (old.family.test i).geometry.epsilon j) →
      (∀ i, (old.family.test i).geometry.sideWeight + 1 ≤ weight) →
      (∀ i, power ≤ (old.family.test i).geometry.sidePower) →
      ClockValuesAtMost old.family.threshold 0 →
      ∃ (N : ℕ) (next : SelectedHistoryFamily available rate W),
        let idx (i : ℕ) := i + N
        next.Exact ∧ (old.reindexCofinal idx (tendsto_add_atTop_nat N)).Successor shift next ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) ∧
        ExpressionsKept old.family next.family ∧ UniformGoodContourPhase next.family ∧
        SelectedReplyEstimates next ∧ ClockValuesAtMost next.family.threshold 0 ∧
        WindowTrackedPath V near next.family (O.reindex idx) box ∧
        WindowTrackedFamily V near growth next.family next.evaluation ∧
        SelectedRateEstimates next growth ∧
        (∀ i, (next.family.test i).geometry.sidePower = power ∧ (next.family.test i).geometry.sideWeight = weight ∧
          (next.family.test i).geometry.epsilon = angle) ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        source ≤ next.bounds.sourcePrecision ∧ join ≤ next.bounds.joinPrecision ∧
        (∀ q : PacketSourceIndex next.bounds.toUniformPacketBounds, q.term.mechanism.joinIndex = none)

def PreparedWindowWordFrame.NestedPrescribedCutoffSuccessors (P : PreparedWindowWordFrame C growth)
    {plan : ∀ R, PlannedPacketRequest C R} (available : PacketAvailability C plan) (rate : ℝ)
    (a : P.answers.Answer) (angle : Fin m → ℝ) (shift weight power : ℝ)
    (source join : ℝ) : Prop :=
  NestedPrescribedCutoffSuccessorsOn P.chart P.near P.answers available rate a angle shift weight power source join

private theorem PreparedWindowWordFrame.NestedPrescribedCutoffSuccessors.transport (P : PreparedWindowWordFrame C growth)
    {plan plan' : ∀ R, PlannedPacketRequest C R} {A : PacketAvailability C plan} {A' : PacketAvailability C plan'}
    {rate rate' : ℝ} (planEq : plan = plan') (supplyEq : HEq A A') (rateEq : rate = rate')
    {a : P.answers.Answer} {angle : Fin m → ℝ} {shift weight power source join : ℝ} :
    PreparedWindowWordFrame.NestedPrescribedCutoffSuccessors P A rate a angle shift weight power source join →
    PreparedWindowWordFrame.NestedPrescribedCutoffSuccessors P A' rate' a angle shift weight power source join := by
  subst plan'
  subst rate'
  have same := eq_of_heq supplyEq
  subst A'
  exact id

/-- A single local bounded window gives the numerical advance of its
selected continuation, with exact states in the given availability. -/
theorem exists_nestedPrescribedCutoffSuccessors_withRecording_of_rays
    (V : ServedChart C) (near : Set (ComplexSpace n)) (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} {available : PacketAvailability C plan}
    {rate : ℝ}
    (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (lead power weight history : ℝ) (history0 : 0 ≤ history)
    (low : 2 < power) (high : power ≤ V.power)
    (serve : ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
      R.backstep < (P.admission a).backstep → box ⊆ (P.admission a).ordinary.larger →
      WindowTrackedPath V near A O box →
      WindowRaySamplesAtAngles V near (P.admission a) angle history weight A O box)
    {source join : ℝ} (precise : P.PreciseAtWithCutoffs a angle source join)
    (prior : ∀ {R}, SelectedHistoryFamily available rate R → Prop)
    (record : SelectedHistoryFamily available rate (P.working a) → Prop)
    (register : PreparedWindowRecording P near a record) :
    ∃ shift : ℝ, 0 ≤ shift ∧ (P.working a).backstep + lead ≤ shift ∧
      NestedPrescribedCutoffSuccessorsWithRecords V near P available rate a angle shift weight power source join @prior record := by
  let shift := max (history + 2 * (P.admission a).backstep + 3) ((P.working a).backstep + lead)
  have delay : history + 2 * (P.admission a).backstep + 3 ≤ shift := le_max_left _ _
  have nonneg : 0 ≤ shift := by linarith [(P.admission a).backstep_positive]
  refine ⟨shift, nonneg, le_max_right _ _, ?_⟩
  intro R shorter old O box _ held tracked fits closed kept narrow margin powerOld clock
  obtain ⟨N, next, exact, _, successor, rooms, expressions, phase, estimates, clockNext, path, evaluated,
    rates, stored, actual, listed, sourceLow, joinLow, charges⟩ :=
    selected_window_successor_on_nested_vector_withRecording P a word record register old held tracked
      closed angle angle0 kept history0 low high narrow margin powerOld (serve shorter fits tracked) precise delay
  exact ⟨N, next, exact, successor, rooms, expressions, phase, estimates, clockNext clock, path, evaluated, rates,
    actual, listed, sourceLow, joinLow, charges, stored⟩

/-- Use a fixed state embedding to record the nested cutoff family. -/
theorem exists_nestedPrescribedCutoffSuccessors_withRecords_of_rays
    (V : ServedChart C) (near : Set (ComplexSpace n)) (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} {available : PacketAvailability C plan}
    {rate : ℝ} (embed : PreparedHistoryEmbedding P near available)
    (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (lead power weight history : ℝ) (history0 : 0 ≤ history)
    (low : 2 < power) (high : power ≤ V.power)
    (serve : ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
      R.backstep < (P.admission a).backstep → box ⊆ (P.admission a).ordinary.larger →
      WindowTrackedPath V near A O box →
      WindowRaySamplesAtAngles V near (P.admission a) angle history weight A O box)
    {source join : ℝ} (precise : P.PreciseAtWithCutoffs a angle source join)
    (prior : ∀ {R}, SelectedHistoryFamily available rate R → Prop)
    (record : SelectedHistoryFamily available rate (P.working a) → Prop)
    (store : ∀ S : SelectedHistoryFamily available rate (P.working a),
      (∀ i, ∃ h : PreparedTrackedState near P, h.answer = a ∧ S.history i = embed.history h) →
      WindowTrackedFamily V near growth S.family S.evaluation → record S) :
    ∃ shift : ℝ, 0 ≤ shift ∧ (P.working a).backstep + lead ≤ shift ∧
      NestedPrescribedCutoffSuccessorsWithRecords V near P available rate a angle shift weight power source join @prior record := by
  have register : PreparedWindowRecording P near a record := by
    intro Q
    let history (q : ℕ) := embed.history (Q.member q)
    let states (q : ℕ) := embed.state (Q.member q)
    exact ⟨history, states, store (Q.select history states) (fun q => ⟨Q.member q, rfl, rfl⟩) Q.tracked⟩
  exact exists_nestedPrescribedCutoffSuccessors_withRecording_of_rays V near P a word angle angle0 lead power weight
    history history0 low high (@serve) precise @prior record register

/-- A single local bounded window gives the numerical advance of its
selected continuation, with exact states in the given availability. -/
theorem exists_nestedPrescribedCutoffSuccessors_of_rays
    (V : ServedChart C) (near : Set (ComplexSpace n)) (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R, PlannedPacketRequest C R} {available : PacketAvailability C plan}
    {rate : ℝ} (embed : PreparedHistoryEmbedding P near available)
    (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (lead power weight history : ℝ) (history0 : 0 ≤ history)
    (low : 2 < power) (high : power ≤ V.power)
    (serve : ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
      R.backstep < (P.admission a).backstep → box ⊆ (P.admission a).ordinary.larger →
      WindowTrackedPath V near A O box →
      WindowRaySamplesAtAngles V near (P.admission a) angle history weight A O box)
    {source join : ℝ} (precise : P.PreciseAtWithCutoffs a angle source join) :
    ∃ shift : ℝ, 0 ≤ shift ∧ (P.working a).backstep + lead ≤ shift ∧
      NestedPrescribedCutoffSuccessorsOn V near P available rate a angle shift weight power source join := by
  obtain ⟨shift, shift0, advance, next⟩ :=
    exists_nestedPrescribedCutoffSuccessors_withRecords_of_rays V near P embed a word angle angle0 lead
      power weight history history0 low high (@serve) precise (fun {_} _ => True) (fun _ => True) (fun _ _ _ => trivial)
  refine ⟨shift, shift0, advance, ?_⟩
  intro R shorter old O box held tracked fits closed kept narrow margin powerOld clock
  obtain ⟨N, family, exact, successor, rooms, expressions, phase, estimates, ready, path, evaluated, rates,
    actual, listed, sourceFloor, joinFloor, sources, _⟩ :=
    next shorter old trivial held tracked fits closed kept narrow margin powerOld clock
  exact ⟨N, family, exact, successor, rooms, expressions, phase, estimates, ready, path, evaluated, rates,
    actual, listed, sourceFloor, joinFloor, sources⟩

/-- The actual answer supplies its cutoff sources on the selected
word's datum, with one advance serving every family through the request. -/
theorem PreparedWindowWordFrame.exists_nestedPrescribedCutoffSuccessors (P : PreparedWindowWordFrame C growth)
    (a : P.answers.Answer) (word : [] ∈ (P.answers.working a).derivatives)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (below : ∀ j, angle j ≤ (P.answers.admission a).maximumJoinEpsilon j)
    (lead power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {source join : ℝ}
    (precise : P.answers.PreciseAtWithCutoffs a angle source join) :
    ∃ shift weight : ℝ, 0 ≤ shift ∧ (P.answers.working a).backstep + lead ≤ shift ∧ sideFloor ≤ weight ∧
      PreparedWindowWordFrame.NestedPrescribedCutoffSuccessors P P.datum.pathSupply P.datum.uniform_forward_anchors.rateConstant
        a angle shift weight power source join := by
  obtain ⟨history, weight, history0, side, serve⟩ :=
    PreparedWindowWordFrame.raySamples_atVector_withSideFloor P a angle sideFloor angle0 below
  let H := P.answers.windowHistoryStates P.first P.paid P.joins P.service P.regime P.within P.below
  let embed : PreparedHistoryEmbedding P.answers P.near H.availability := ⟨id, fun _ => rfl⟩
  obtain ⟨shift, nonneg, paid, advance⟩ :=
    exists_nestedPrescribedCutoffSuccessors_of_rays P.chart P.near P.answers embed a word angle angle0
      lead power weight history history0 low high (@serve) precise
  exact ⟨shift, weight, nonneg, paid, side,
    PreparedWindowWordFrame.NestedPrescribedCutoffSuccessors.transport P P.planEq P.supplyEq P.rateEq.symm advance⟩

/-- The fixed room service pays the recorded continuation at any of its
selected answers. -/
theorem PreparedWindowWordFrame.recordedCutoffContinuation (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives) :
    RecordedCutoffContinuation P.chart P.near P.datum P.answers answer := by
  intro angle angle0 capped lead power sideFloor low high precise
  obtain ⟨shift, weight, shift0, advance, floor, next⟩ :=
    PreparedWindowWordFrame.exists_nestedPrescribedCutoffSuccessors P answer word angle angle0 capped
      lead power sideFloor low high precise
  refine ⟨shift, weight, shift0, advance, floor, ?_⟩
  intro R before old O box _ tracked strips within closed pinned smaller side power clock
  obtain ⟨N, S, exact, successor, rooms, expressions, phase, estimates, ready, path, held, rates,
    numeric, listed, sourceFloor, joinFloor, cutoffs⟩ :=
    next before old tracked strips within closed pinned smaller side power clock
  exact ⟨N, S, exact, successor, rooms, expressions, phase, estimates, ready, path, held, rates,
    numeric, listed, sourceFloor, joinFloor, cutoffs, (P.certify _ _).mpr ⟨answer, rfl, held⟩⟩

theorem PreparedWindowWordFrame.trackedCertificatesOnTails (P : PreparedWindowWordFrame C growth) :
    TrackedCertificatesOnTails P.chart P.near P.datum growth := by
  intro R S cert held N
  obtain ⟨answer, atR, _⟩ := (P.certify _ _).mp cert
  exact (P.certify _ _).mpr ⟨answer, atR, held.reindex _⟩

/-- A window for the selected admission supplies its recorded
continuations. The old rate constant follows the same free paths. -/
theorem recordedCutoffContinuation_of_recording
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives)
    (room : RealNeighbourhood V.chart near) (regime : PacketRegimeWitness C)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {depth : RayDepth V.chart} {jets : ℕ}
    (window : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission a))
    (register : PreparedWindowRecording P near a (D.uniform_forward_anchors.certified (P.working a))) :
    RecordedCutoffContinuation V near D P a := by
  intro angle angle0 capped lead power sideFloor low high precise
  let W := P.admission a
  obtain ⟨history, weight, history0, side, serve⟩ :=
    raySamples_atVector_of_localWindow V room regime backgrounds W W (PacketRequest.SameBeforeCeiling.refl W)
      window angle sideFloor angle0 capped capped
  obtain ⟨shift, shift0, advance, next⟩ :=
    exists_nestedPrescribedCutoffSuccessors_withRecording_of_rays V near P a word angle angle0
      lead power weight history history0 low high (@serve) precise
      (fun {R} S => D.uniform_forward_anchors.certified R S)
      (D.uniform_forward_anchors.certified (P.working a)) register
  exact ⟨shift, weight, shift0, advance, side, next⟩

/-- A window for the selected admission supplies its recorded
continuations. The old rate constant follows the same free paths. -/
theorem recordedCutoffContinuation_of_fittedWindow
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives)
    (embed : PreparedHistoryEmbedding P near D.pathSupply)
    (room : RealNeighbourhood V.chart near) (regime : PacketRegimeWitness C)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {depth : RayDepth V.chart} {jets : ℕ}
    (window : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission a))
    (certify : ∀ S : ControlledHistoryFamily D (P.working a),
      (∀ i, ∃ h : PreparedTrackedState near P, h.answer = a ∧ S.history i = embed.history h) →
      WindowTrackedFamily V near growth S.family S.evaluation →
      D.uniform_forward_anchors.certified (P.working a) S) :
    RecordedCutoffContinuation V near D P a := by
  apply recordedCutoffContinuation_of_recording V near D P a word room regime backgrounds window
  intro Q
  let history (q : ℕ) := embed.history (Q.member q)
  let states (q : ℕ) := embed.state (Q.member q)
  exact ⟨history, states, certify (Q.select history states) (fun q => ⟨Q.member q, rfl, rfl⟩) Q.tracked⟩

#print axioms recordedCutoffContinuation_of_recording
#print axioms recordedCutoffContinuation_of_fittedWindow
#print axioms PreparedWindowWordFrame.recordedCutoffContinuation
#print axioms PreparedWindowWordFrame.trackedCertificatesOnTails
#print axioms exists_nestedPrescribedCutoffSuccessors_withRecording_of_rays
#print axioms exists_nestedPrescribedCutoffSuccessors_withRecords_of_rays
#print axioms exists_nestedPrescribedCutoffSuccessors_of_rays
#print axioms PreparedWindowWordFrame.exists_nestedPrescribedCutoffSuccessors

#print axioms PreparedWindowWordFrame.exists_nestedPrescribedSuccessors

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
