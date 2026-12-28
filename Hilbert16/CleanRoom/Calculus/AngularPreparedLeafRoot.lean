import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedRoot
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
/-! # The prepared initial coupling of a chosen exponent

The seed supplies the fitted strip on the actual answer. A later
joinless answer supplies the initial coupling, with its finite labels,
clock and path. Source: 03-separation.tex:91–112,270–294,1211–1224,
1335–1354; 04-calculus.tex:42–77,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The neutral source charge uses the same reply and its cutoff
precision. -/
theorem PreparedScalarAnswers.PreciseAtWithCutoffs.withZeroCharge
    {Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
    {P : PreparedScalarAnswers carrier Out growth} {a : P.Answer}
    {ε : Fin m → ℝ} {source join : ℝ} (precise : P.PreciseAtWithCutoffs a ε source join) :
    P.PreciseAtWithCharges a ε source join (fun _ => 0) := by
  intro ι B room carried angles seed
  obtain ⟨O, rates, _, reply⟩ := precise ι B room carried angles seed
  exact ⟨O, rates, fun q => mul_nonneg q.term.precision_positive.le q.term.costLower_positive.le, reply⟩

set_option maxHeartbeats 6000000 in
/-- Select the working root and its numbers before lifting points on
its seed. The continuation preserves the marked paths of the seed. -/
theorem exists_workingRoot_of_recordedSelection
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ell : Space m) (joinless : (P.working seed).retainedJoins = ∅)
    (selected : PreparedPhaseSelection P seed (firstLeafRootRequest F (P.working seed) ell))
    (recorded : RecordedCutoffContinuation V near D P selected.answer)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j) (side power : ℝ)
    (low : 2 < power) (high : power ≤ V.power) :
    let R := P.working seed
    let root := selected.answer
    ∃ (shift weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.working root).maximumJoinEpsilon j) ∧
      (P.working root).retainedJoins = ∅ ∧ (P.working root).ordinary.larger = R.ordinary.larger ∧
      ∀ S : ControlledHistoryFamily D R,
        D.uniform_forward_anchors.certified R S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        PreparedWindowSeedControls V near S.family side → ClockValuesAtMost S.family.threshold 0 →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D C.firstBand ell),
          WindowWorkingPrefixWithCharges V near growth R.ordinary (P.working root) 0 weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  dsimp only
  let R := P.working seed
  let ask := firstLeafRootRequest F R ell
  let root := selected.answer
  obtain ⟨angle, bounds, _, narrower⟩ := selected.exists_angles R.maximumJoinEpsilon cap
    R.maximumJoinEpsilon_positive cap0 (fun _ _ => le_rfl)
  have payment : ask.Refines (P.working root) := selected.refines
  have noJoins : (P.working root).retainedJoins = ∅ :=
    selected.joins.trans ((firstLeafRootRequest_joins F R ell).trans joinless)
  have enough : 2 ≤ (P.working root).collarWindowConstant :=
    (le_max_right R.collarWindowConstant (2 : ℝ)).trans selected.paid.collar
  obtain ⟨shift, weight, shift0, _, floor, next⟩ := recorded angle
    (fun j => (bounds j).1) (fun j => (bounds j).2) 0 power (side + 1) low high (cutoffs root angle)
  obtain ⟨delay, weight', delay0, _, start⟩ := exists_coupledRoot_of_recordedSuccessors V near D P root
    selected.earlier_admission ell joinless payment noJoins enough angle power (side + 1)
    ⟨shift, weight, shift0, floor, next⟩
  refine ⟨delay, weight', angle, delay0, bounds, noJoins, selected.ordinary_eq, ?_⟩
  intro S certified held seedFit clock
  have noHeld (j : Fin m) : j ∉ R.retainedJoins := by rw [joinless]; exact Finset.notMem_empty _
  obtain ⟨N, Q, state, reached⟩ := start S R.ordinary certified held seedFit.strip selected.fit clock
    (fun i j => ((narrower j (noHeld j)).1).trans_eq (congrFun (seedFit.angles i).symm j))
    (fun i => add_le_add_left (seedFit.side i) 1) (fun i => high.trans_eq (seedFit.power i).symm)
  exact ⟨N, Q, state, reached⟩

set_option maxHeartbeats 6000000 in
/-- Select the working root and its numbers before lifting points on
its seed. The continuation preserves the marked paths of the seed. -/
theorem PreparedWindowWordFrame.exists_workingRootAtSelectedCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.answers.Answer) (ell : Space m) (joinless : (P.answers.working seed).retainedJoins = ∅)
    (selected : PreparedPhaseSelection P.answers seed (firstLeafRootRequest F (P.answers.working seed) ell))
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j) (side power : ℝ)
    (low : 2 < power) (high : power ≤ P.chart.power) :
    let R := P.answers.working seed
    let root := selected.answer
    ∃ (shift weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.answers.working root).maximumJoinEpsilon j) ∧
      (P.answers.working root).retainedJoins = ∅ ∧ (P.answers.working root).ordinary.larger = R.ordinary.larger ∧
      ∀ S : ControlledHistoryFamily P.datum R,
        P.datum.uniform_forward_anchors.certified R S →
        WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
        PreparedWindowSeedControls P.chart P.near S.family side → ClockValuesAtMost S.family.threshold 0 →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix P.datum C.firstBand ell),
          WindowWorkingPrefixWithCharges P.chart P.near growth R.ordinary (P.answers.working root) 0 weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  exact exists_workingRoot_of_recordedSelection P.chart P.near P.datum P.answers cutoffs seed ell joinless selected
    (PreparedWindowWordFrame.recordedCutoffContinuation P selected.answer selected.phase) cap cap0 side power low high

set_option maxHeartbeats 6000000 in
/-- Select the working root and its numbers before lifting points on
its seed. The continuation preserves the marked paths of the seed. -/
theorem PreparedWindowWordFrame.exists_workingRootAtCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.answers.Answer) (ell : Space m) (joinless : (P.answers.working seed).retainedJoins = ∅)
    (fits : OrdinaryRoomFits C (P.answers.working seed) (firstLeafRootRequest F (P.answers.working seed) ell))
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j) (side power : ℝ)
    (low : 2 < power) (high : power ≤ P.chart.power) :
    let R := P.answers.working seed
    ∃ (root : P.answers.Answer) (shift weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.answers.working root).maximumJoinEpsilon j) ∧
      (P.answers.working root).retainedJoins = ∅ ∧ (P.answers.working root).ordinary.larger = R.ordinary.larger ∧
      ∀ S : ControlledHistoryFamily P.datum R,
        P.datum.uniform_forward_anchors.certified R S →
        WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
        PreparedWindowSeedControls P.chart P.near S.family side → ClockValuesAtMost S.family.threshold 0 →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix P.datum C.firstBand ell),
          WindowWorkingPrefixWithCharges P.chart P.near growth R.ordinary (P.answers.working root) 0 weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  let R := P.answers.working seed
  let ask := firstLeafRootRequest F R ell
  have fitting : OrdinaryRoomFits C (R.withRoom ask.ordinary) ask := by
    have room : R.withRoom ask.ordinary = R := by
      change R.withRoom R.ordinary = R
      cases R
      rfl
    rw [room]
    exact fits
  obtain ⟨root⟩ := P.answers.exists_phaseSelection seed ask (firstLeafRootRequest_extension F R ell) fitting
  obtain ⟨shift, weight, angle, ready⟩ :=
    PreparedWindowWordFrame.exists_workingRootAtSelectedCutoffs P cutoffs seed ell joinless root cap cap0 side power low high
  exact ⟨root.answer, shift, weight, angle, ready⟩

#print axioms PreparedScalarAnswers.PreciseAtWithCutoffs.withZeroCharge
#print axioms exists_workingRoot_of_recordedSelection
#print axioms PreparedWindowWordFrame.exists_workingRootAtSelectedCutoffs
#print axioms PreparedWindowWordFrame.exists_workingRootAtCutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
