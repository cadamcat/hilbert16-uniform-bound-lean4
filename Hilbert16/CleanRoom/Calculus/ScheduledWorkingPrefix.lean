import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ScheduledChildContour
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
/-! # Read the finite prefix using the selected scalar replies

The finite choices precede the numerical contours. Each estimate
uses the recorded scalar answer at the chosen occurrence and the
certified histories of the same calculation.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- Select the working root and its numbers before lifting points on
its seed. The continuation preserves the marked paths of the seed. -/
theorem exists_workingRoot_of_scheduledSelection
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ell : Space m) (joinless : (P.working seed).retainedJoins = ∅)
    (selected : ScheduledPhaseSelection P seed (firstLeafRootRequest F (P.working seed) ell))
    (recorded : ScheduledCutoffContinuation V near D P selected.answer)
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
  obtain ⟨delay, weight', delay0, _, start⟩ := exists_coupledRoot_of_scheduledSuccessors V near D P root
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
/-- Advance the selected exponent on the same prepared scalar answers.
The earlier upgrades and the chosen continuation share a cofinal tail. -/
theorem exists_workingAdvance_of_scheduledSelections
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (parent : P.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (room : O.larger ⊆ (P.working parent).ordinary.larger)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.working parent).retainedJoins, eps j ≤ (P.working parent).maximumJoinEpsilon j)
    (joins : (P.working parent).retainedJoins = Finset.univ.filter (· < p))
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ V.power)
    (priorChoice : ∀ c ∈ earlierChildSet C p ell (ell p),
      ScheduledPhaseSelection P parent (childRequestAt C (P.working parent) p ell c 1 one_pos))
    (chosen : ScheduledPhaseSelection P parent (childRequestAt C (P.working parent) p ell (ell p) 1 one_pos))
    (earlierRecorded : ∀ c (hc : c ∈ earlierChildSet C p ell (ell p)),
      ScheduledCutoffContinuation V near D P (priorChoice c hc).answer)
    (recorded : ScheduledCutoffContinuation V near D P chosen.answer)
    (zero : ∀ c ∈ earlierChildSet C p ell (ell p), ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let R := P.working parent
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    ∃ (next : P.Answer) (shift clock weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ clock ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.working next).maximumJoinEpsilon j) ∧
      (P.working next).retainedJoins = Finset.univ.filter (· < nextBand) ∧
      (P.working next).ordinary.larger = R.ordinary.larger ∧ next = chosen.answer ∧
      ∀ Q : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps Q →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithCharges V near growth O (P.working next) clock weight power 0 angle Q' ∧
          CofinalRoomAdvance Q.source Q'.source N shift := by
  classical
  dsimp only
  let R := P.working parent
  let nextBand : Fin m := ⟨p.val + 1, hp⟩
  obtain ⟨prior, pass⟩ := exists_workingEarlier_of_scheduledSelections V near D P tails regime cutoffs parent p ell (ell p) hp
    O room eps extra eps0 extra0 epsBound joins old side power old0 powerLow powerHigh priorChoice earlierRecorded zero
  let number (t : ℝ) : EarlierUpgradeNumbers :=
    if covered : t ∈ earlierChildSet C p ell (ell p) then prior t covered else ⟨1, 1, 0, one_pos, one_pos⟩
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have down (i j : Fin m) (order : i ≤ j) (held : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, order.trans_lt (before j held)⟩
  have fresh : p ∉ R.retainedJoins := fun h => lt_irrefl p (before p h)
  obtain ⟨B, exactAnswer, _⟩ := ScheduledPhaseSelection.exists_childContourOn V near D P parent p ell (ell p) hp chosen
    (cutoffs chosen.answer) eps extra eps0 extra0 epsBound fresh number
  let W := P.working B.answer
  let clock := workingChildClockBound old 0 0 B.lead
  have clock0 : 0 ≤ clock := old0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have nextJoins : W.retainedJoins = Finset.univ.filter (· < nextBand) := by
    rw [B.joins, joins]
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    change (j = p ∨ j.val < p.val) ↔ j.val < p.val + 1
    constructor
    · rintro (rfl | earlier)
      · exact Nat.lt_succ_self _
      · omega
    · intro earlier
      by_cases last : j.val = p.val
      · exact Or.inl (Fin.ext last)
      · exact Or.inr (by omega)
  obtain ⟨shift, weight, shift0, _, advance⟩ := exists_nestedCutoffAdvance_of_scheduledContinuation
    (old := old) V near D P B.answer (exactAnswer.symm ▸ recorded) tails B.backstep p ell hp B.angle B.positive B.cap power (side + 1)
    powerLow powerHigh B.small B.lead_nonnegative one_pos B.seam
    (childRequestAtNamed_refinesExceptAngles B.demands.exceptAngles) B.demands.exceptAngles B.window B.joins B.cutoff
  refine ⟨B.answer, shift, clock, weight, B.angle, shift0, clock0, fun j => ⟨B.positive j, B.cap j⟩,
    nextJoins, Subset.antisymm B.demands.exceptAngles.larger B.room, exactAnswer, ?_⟩
  intro Q state
  obtain ⟨N, earlier, siblings, tail, kept, paid⟩ := pass Q state
  have ready : SelectedEarlierReady (earlierChildSet_finite C p ell (ell p)).toFinset number earlier := by
    refine ⟨fun c hc => siblings c ((Set.Finite.mem_toFinset _).mp hc), fun c hc => ?_⟩
    have member := (Set.Finite.mem_toFinset _).mp hc
    simpa only [number, dite_eq_left member] using paid c member
  have request : earlier.request = R := kept.request
  have childClosed (i j : Fin m) (order : i ≤ j)
      (hj : j ∈ earlier.request.retainedJoins) : i ∈ earlier.request.retainedJoins := by
    rw [request] at hj ⊢
    exact down i j order hj
  have childHeld (j : Fin m) (hj : j ∈ earlier.request.retainedJoins) : B.angle j = eps j := by
    rw [request] at hj
    exact B.retained j hj
  have childNew (j : Fin m) (hj : j ∉ earlier.request.retainedJoins) : 2 * B.angle j ≤ eps j := by
    rw [request] at hj
    exact B.narrowed j hj
  obtain ⟨M, Q', settled, step⟩ := advance earlier O side eps kept (room.trans B.room) ready
    childClosed childHeld childNew le_rfl
  have aligned : CofinalRoomAdvance Q.source earlier.source N 0 := by
    simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl Q.source).on_working_prefix_tail tail
  exact ⟨M + N, Q', settled, by simpa only [zero_add] using aligned.trans step⟩

set_option maxHeartbeats 6000000 in
/-- The measured prefix uses the already scheduled replies up to its
selected band. Its angles and leads precede the family. -/
theorem exists_workingPrefix_of_scheduledData
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (extra : Fin m → ℝ) (extra0 : ∀ j, 0 < extra j) (seedSide power : ℝ)
    (low : 2 < power) (high : power ≤ V.power) {p : Fin m} {parent : P.Answer}
    (schedule : ScheduledPrefix P seed (exponentCoordinates m ν) p parent)
    (recorded : ∀ a ∈ schedule.answers, [] ∈ (P.working a).derivatives → ScheduledCutoffContinuation V near D P a) :
    let R := P.working seed
    let ell := exponentCoordinates m ν
    ∃ (shift clock weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ clock ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.working parent).maximumJoinEpsilon j) ∧
      (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
      (P.working parent).ordinary.larger = R.ordinary.larger ∧
      ∀ S : ControlledHistoryFamily D R,
        D.uniform_forward_anchors.certified R S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        PreparedWindowSeedControls V near S.family seedSide → ClockValuesAtMost S.family.threshold 0 →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell),
          WindowWorkingPrefixWithCharges V near growth R.ordinary (P.working parent) clock weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  classical
  dsimp only
  let R := P.working seed
  let ell := exponentCoordinates m ν
  induction schedule with
  | first root =>
    obtain ⟨shift, weight, angle, shift0, angles, joins, room, enter⟩ :=
      exists_workingRoot_of_scheduledSelection V near D P cutoffs seed ell joinless root
        (recorded root.answer (by simp [ScheduledPrefix.answers]) root.phase) extra extra0 seedSide power low high
    refine ⟨shift, 0, weight, angle, shift0, le_rfl, angles, ?_, room, enter⟩
    rw [joins]
    ext j
    simp [Fin.lt_def, C.firstBand_zero]
  | @advance j parent hp prefixSchedule siblings along ih =>
    have prior (a : P.Answer) (used : a ∈ prefixSchedule.answers) (word : [] ∈ (P.working a).derivatives) :
        ScheduledCutoffContinuation V near D P a :=
      recorded a (by simp only [ScheduledPrefix.answers, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl used)) word
    obtain ⟨shift, clock, weight, eps, shift0, clock0, angles, joins, room, enter⟩ := ih prior
    obtain ⟨next, later, clock', weight', angle, later0, clock'0, bounds, joins', room', selected, advance⟩ :=
      exists_workingAdvance_of_scheduledSelections V near D P tails regime cutoffs parent j ell hp R.ordinary
        (by rw [room]) eps extra (fun l => (angles l).1) extra0 (fun l _ => (angles l).2) joins
        clock weight power clock0 low high siblings along
        (fun c hc => recorded (siblings c hc).answer (by
          simp only [ScheduledPrefix.answers, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inr (ScheduledPrefix.sibling_mem j parent ell siblings hc))) (siblings c hc).phase)
        (recorded along.answer (by simp [ScheduledPrefix.answers]) along.phase)
        (fun c hc => earlier_zeroSubtree_of_firstNegative positive negative j c hc.2)
    subst next
    refine ⟨shift + later, clock', weight', angle, add_nonneg shift0 later0, clock'0,
      bounds, joins', room'.trans room, ?_⟩
    intro S certified tracked controls rates
    obtain ⟨N, Q, prepared, reached⟩ := enter S certified tracked controls rates
    obtain ⟨M, Q', settled, moved⟩ := advance Q prepared
    exact ⟨M + N, Q', settled, reached.trans moved⟩

#print axioms exists_workingRoot_of_scheduledSelection
#print axioms exists_workingAdvance_of_scheduledSelections
#print axioms exists_workingPrefix_of_scheduledData

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
