import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularPrescribedChildCoupling
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Recorded successors on the exact scheduled contours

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

/-- The selected answer serves at a fixed delay, side weight and contour
vector on the literal old paths of its availability. -/
def ScheduledCutoffSuccessors (V : ServedChart C) (near : Set (ComplexSpace n))
    (P : ScheduledScalarData V.carrier C growth)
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
def ScheduledCutoffContinuation (V : ServedChart C) (near : Set (ComplexSpace n))
    (D : PacketData C) (P : ScheduledScalarData V.carrier C growth) (a : P.Answer) : Prop :=
  ∀ (angle : Fin m → ℝ), (∀ j, 0 < angle j) → (∀ j, angle j ≤ (P.admission a).maximumJoinEpsilon j) →
    ∀ lead power sideFloor : ℝ, 2 < power → power ≤ V.power → P.PreciseAtWithCutoffs a angle 0 0 →
    ∃ shift weight : ℝ, 0 ≤ shift ∧ (P.working a).backstep + lead ≤ shift ∧ sideFloor ≤ weight ∧
      ScheduledCutoffSuccessors V near P D.pathSupply D.uniform_forward_anchors.rateConstant
        a angle shift weight power 0 0 (fun {R} S => D.uniform_forward_anchors.certified R S)
        (D.uniform_forward_anchors.certified (P.working a))

set_option maxHeartbeats 5500000 in
/-- The first coupled prefix uses the certified family of the selected
cutoff reply, with the same numerical rooms as that reply. -/
theorem exists_coupledRoot_of_scheduledSuccessors
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth) (answer : P.Answer)
    {R : PacketRequest m n k b} (before : R.backstep < (P.admission answer).backstep)
    (ell : Space m) (joinless : R.retainedJoins = ∅)
    (fits : (firstLeafRootRequest F R ell).Refines (P.working answer))
    (noJoins : (P.working answer).retainedJoins = ∅)
    (window : 2 ≤ (P.working answer).collarWindowConstant)
    (angle : Fin m → ℝ) (power sideFloor : ℝ)
    (continuations : ∃ shift weight : ℝ, 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ScheduledCutoffSuccessors V near P D.pathSupply D.uniform_forward_anchors.rateConstant
        answer angle shift weight power 0 0 (fun {R} S => D.uniform_forward_anchors.certified R S)
        (D.uniform_forward_anchors.certified (P.working answer))) :
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (S : ControlledHistoryFamily D R) (O : OrdinaryRoom n b),
        D.uniform_forward_anchors.certified R S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ O.larger) →
        O.larger ⊆ (P.admission answer).ordinary.larger →
        ClockValuesAtMost S.family.threshold 0 →
        (∀ i j, 2 * angle j ≤ (S.family.test i).geometry.epsilon j) →
        (∀ i, (S.family.test i).geometry.sideWeight + 1 ≤ sideFloor) →
        (∀ i, power ≤ (S.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D C.firstBand ell),
          WindowWorkingPrefixWithCharges V near growth O (P.working answer) 0 weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  obtain ⟨shift, weight, shift0, floor, next⟩ := continuations
  refine ⟨shift, weight, shift0, floor, ?_⟩
  intro S O certified held tracked inside clock smaller side powers
  obtain ⟨strip, box, strips, contained⟩ := tracked
  have none (j : Fin m) : j ∉ R.retainedJoins := by rw [joinless]; exact Finset.notMem_empty _
  obtain ⟨N, nextS, exact, moved, rooms, _, _, _, ownClock, trackedNext, markedNext, rates,
      numeric, listed, _, _, _, cert⟩ :=
    next before S certified held strips (contained.trans inside) (fun _ j _ h => (none j h).elim)
      (fun _ j h => (none j h).elim) (fun i j _ => smaller i j)
      (fun i => (side i).trans floor) powers clock
  obtain ⟨coupling, _, seam, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds_with_seam (D := D) (ell := ell) fits noJoins nextS exact
  have farClock : coupling.control.far.threshold.ClockFree := sameFar.symm ▸ rates.clockFree
  have boundsClock : coupling.coupled.bounds.threshold.ClockFree := by
    rw [sameBounds, ← sameFar]
    exact farClock
  let Q : TerminalWorkingPrefix D C.firstBand ell := ⟨P.working answer, nextS, coupling, window, cert⟩
  exact ⟨N, Q, ⟨rfl, exact, listed, clockValuesAtMost_of_clockFree farClock 0,
    clockValuesAtMost_of_clockFree boundsClock 0, ownClock, markedNext,
    ⟨strip.reindex (fun i => i + N), box, trackedNext, contained⟩,
    fun i j => congrFun (numeric i).2.2 j,
    fun i => (numeric i).2.1.le, fun i => (numeric i).1.ge,
    fun i sign => zero_le_one.trans (seam i sign).ge⟩,
    CofinalRoomAdvance.of_successor N moved rooms⟩

set_option maxHeartbeats 4400000 in
/-- The measured child couples to the earlier prefix on the actual
word frame. The numerical current angle and side come from its reply. -/
theorem exists_coupledCutoffChild_of_scheduledSuccessors
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (answer : P.Answer)
    {R : PacketRequest m n k b} (before : R.backstep < (P.admission answer).backstep)
    (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (angle : Fin m → ℝ) (power sideFloor : ℝ)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix D p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R seamDemand p ell a hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles (P.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.working answer))
    (window : R.collarWindowConstant ≤ (P.working answer).collarWindowConstant)
    (joins : (P.working answer).retainedJoins = insert p R.retainedJoins)
    (continuations : ∃ shift weight : ℝ, 0 ≤ shift ∧ (P.working answer).backstep + lead ≤ shift ∧ sideFloor ≤ weight ∧
      ScheduledCutoffSuccessors V near P D.pathSupply D.uniform_forward_anchors.rateConstant
        answer angle shift weight power 0 0 (fun {R} S => D.uniform_forward_anchors.certified R S)
        (D.uniform_forward_anchors.certified (P.working answer)))
    (tailCertified : TrackedCertificatesOnTails V near D growth) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let clock := workingChildClockBound old 0 0 bound
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ Q : TerminalWorkingPrefix D p ell, Q.request = R → parentReady Q → Q.source.Exact →
        ClockValuesAtMost Q.coupling.control.far.threshold old →
        ClockValuesAtMost Q.coupling.coupled.bounds.threshold old → ClockValuesAtMost Q.source.family.threshold 0 →
        WindowTrackedFamily V near growth Q.source.family Q.source.evaluation →
        ∀ {O : StripTests n b ℕ} {box : Set (ComplexSpace n)},
          WindowTrackedPath V near Q.source.family O box → box ⊆ (P.admission answer).ordinary.larger →
          (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
          (∀ i j, j ∈ Q.request.retainedJoins → angle j = (Q.source.family.test i).geometry.epsilon j) →
          (∀ i j, j ∉ Q.request.retainedJoins → 2 * angle j ≤ (Q.source.family.test i).geometry.epsilon j) →
          (∀ i, (Q.source.family.test i).geometry.sideWeight + 1 ≤ weight) →
          (∀ i, power ≤ (Q.source.family.test i).geometry.sidePower) →
          ∃ (N : ℕ) (T : TerminalWorkingPrefix D nextBand (Function.update ell p a)),
            T.request = P.working answer ∧ T.source.Exact ∧
            CofinalRoomAdvance Q.source T.source N shift ∧
            ClockValuesAtMost T.coupling.control.far.threshold clock ∧
            ClockValuesAtMost T.coupling.coupled.bounds.threshold clock ∧
            (∀ hp, ClockValuesAtMost (T.coupling.control.inner_proxies hp).far.threshold clock ∧
              (T.coupling.control.inner_proxies hp).offset = 0) ∧
            PrecedingJoinSourceFloor T.coupling.coupled ((min (isolationRate a (angle p) δ κ / 2) 1) ^ 2) ∧
            WindowTrackedPath V near T.source.family (O.reindex (fun i => i + N)) box ∧
            WindowTrackedFamily V near growth T.source.family T.source.evaluation ∧
            (∀ i, (T.source.family.test i).geometry.sidePower = power ∧ (T.source.family.test i).geometry.sideWeight = weight ∧
              (T.source.family.test i).geometry.epsilon = angle) ∧
            (∃ t ∈ T.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
            ClockValuesAtMost T.source.family.threshold 0 := by
  dsimp only
  obtain ⟨shift, weight, shift0, advance, floor, next⟩ := continuations
  refine ⟨shift, weight, shift0, floor, ?_⟩
  intro Q request prepared oldExact oldClock inherited ownClock held O box tracked within closed kept narrow margin powerOld
  obtain ⟨N, S, exact, successor, rooms, expressions, phase, estimates, clock, strips, observed, rates,
      numeric, listed, _, _, cutoffs, certified⟩ :=
    next (request.symm ▸ before) Q.source Q.certified held tracked within closed kept narrow margin powerOld ownClock
  have tailCert := tailCertified Q.source Q.certified held N
  have back : (P.working answer).backstep ≤ R.backstep + shift := by
    linarith [R.backstep_positive]
  have theta : S.controls.epsilon p = angle p :=
    (S.controls.epsilon_fixed 0 p).symm.trans (congrFun (numeric 0).2.2 p)
  obtain ⟨coupling, window', _, controlClock, packetClock, proxies, seam⟩ :=
    TerminalWorkingPrefix.couple_prescribed_child_atCutoffs Q a hp request requestAnglePos fresh prepared oldExact N S exact certified
      tailCert successor advance back demand seamFit window joins expressions phase oldClock inherited
      (clockValuesAtMost_of_clockFree rates.clockFree 0) clock estimates.1 observed theta small
      (fun i => (numeric i).2.1.le) cutoffs
  let T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p a) :=
    ⟨P.working answer, S, coupling, window', certified⟩
  exact ⟨N, T, rfl, exact, CofinalRoomAdvance.of_successor N successor rooms, controlClock, packetClock, proxies, seam, strips, observed, numeric, listed, clock⟩

#print axioms exists_coupledRoot_of_scheduledSuccessors
#print axioms exists_coupledCutoffChild_of_scheduledSuccessors

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
