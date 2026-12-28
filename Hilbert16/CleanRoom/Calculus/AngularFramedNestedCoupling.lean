import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularPrescribedChildCoupling
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.PreparedTerminalChildCut
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.UniformFamilies
/-! # The framed coupled child at its prescribed contour

The working prefix uses the bounds and the cofinal histories of the
same selected word answer. Its coupled pieces keep the fixed original
source charges and the new seam paid by the earlier children.
Source: 03-separation.tex:91–112,142–172,1053–1115,1211–1287;
04-calculus.tex:42–77,223–241,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4400000 in
/-- The measured child couples to the earlier prefix on the actual
word frame. The numerical current angle and side come from its reply. -/
theorem PreparedWindowWordFrame.exists_coupledChild_atNestedVector (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix P.datum p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := P.chart) (near := P.near) (growth := growth)
      R seamDemand p ell a hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles (P.answers.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.answers.working answer))
    (window : R.collarWindowConstant ≤ (P.answers.working answer).collarWindowConstant)
    (joins : (P.answers.working answer).retainedJoins = insert p R.retainedJoins)
    {parentJoin source join : ℝ} (parentJoin0 : 0 < parentJoin) (join0 : 0 < join)
    {charge : PacketAtom C → ℝ} (precise : P.answers.PreciseAtWithCharges answer angle source join charge) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let rate := min (min parentJoin join / 4) (isolationRate a (angle p) δ κ)
    let clock := workingChildClockBound old 0 0 bound
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ Q : TerminalWorkingPrefix P.datum p ell, Q.request = R → parentReady Q → Q.source.Exact →
        (∀ i sign, parentJoin ≤ (Q.coupling.coupled.packet i sign).joinPrecision) →
        ClockValuesAtMost Q.coupling.control.far.threshold old →
        ClockValuesAtMost Q.coupling.coupled.bounds.threshold old → ClockValuesAtMost Q.source.family.threshold 0 →
        WindowTrackedFamily P.chart P.near growth Q.source.family Q.source.evaluation →
        ∀ {O : StripTests n b ℕ} {box : Set (ComplexSpace n)},
          WindowTrackedPath P.chart P.near Q.source.family O box → box ⊆ (P.answers.admission answer).ordinary.larger →
          (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
          (∀ i j, j ∈ Q.request.retainedJoins → angle j = (Q.source.family.test i).geometry.epsilon j) →
          (∀ i j, j ∉ Q.request.retainedJoins → 2 * angle j ≤ (Q.source.family.test i).geometry.epsilon j) →
          (∀ i, (Q.source.family.test i).geometry.sideWeight + 1 ≤ weight) →
          (∀ i, power ≤ (Q.source.family.test i).geometry.sidePower) →
          ∃ (N : ℕ) (T : TerminalWorkingPrefix P.datum nextBand (Function.update ell p a)),
            T.request = P.answers.working answer ∧ T.source.Exact ∧
            CofinalRoomAdvance Q.source T.source N shift ∧
            ClockValuesAtMost T.coupling.control.far.threshold clock ∧
            ClockValuesAtMost T.coupling.coupled.bounds.threshold clock ∧
            (∀ hp, ClockValuesAtMost (T.coupling.control.inner_proxies hp).far.threshold clock ∧
              (T.coupling.control.inner_proxies hp).offset = 0) ∧
            (∀ i sign, rate ≤ (T.coupling.coupled.packet i sign).joinPrecision) ∧
            (∀ i sign q,
              let j := (T.coupling.coupled.packet i sign).sourceBand q
              PieceSourceOrigin T.source.bounds i sign j ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩
                ((T.coupling.coupled.packet i sign).source q) ∨
              (min (rate / 2) 1) ^ 2 ≤ ((T.coupling.coupled.packet i sign).source q).precision *
                ((T.coupling.coupled.packet i sign).source q).costLower) ∧
            WindowTrackedPath P.chart P.near T.source.family (O.reindex (fun i => i + N)) box ∧
            WindowTrackedFamily P.chart P.near growth T.source.family T.source.evaluation ∧
            (∀ i, (T.source.family.test i).geometry.sidePower = power ∧ (T.source.family.test i).geometry.sideWeight = weight ∧
              (T.source.family.test i).geometry.epsilon = angle) ∧
            (∃ t ∈ T.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
            ClockValuesAtMost T.source.family.threshold 0 ∧
            HasAtomSourceCharge T.source.bounds.toUniformPacketBounds charge := by
  dsimp only
  obtain ⟨shift, weight, shift0, advance, floor, next⟩ :=
    PreparedWindowWordFrame.exists_nestedPrescribedSuccessors P answer word angle angle0 capped
      lead power sideFloor low high precise
  refine ⟨shift, weight, shift0, floor, ?_⟩
  intro Q request prepared oldExact joined oldClock inherited ownClock held O box tracked within closed kept narrow margin powerOld
  obtain ⟨N, S, exact, successor, rooms, expressions, phase, estimates, clock, strips, observed, rates,
      numeric, listed, _, joinBound, charges⟩ :=
    next (request.symm ▸ before) Q.source held tracked within closed kept narrow margin powerOld ownClock
  obtain ⟨previous, present, _⟩ := (P.certify Q.request Q.source).mp Q.certified
  let tail := Q.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)
  have tailCert : P.datum.uniform_forward_anchors.certified Q.request tail :=
    (P.certify Q.request tail).mpr ⟨previous, present, held.reindex _⟩
  have certified := (P.certify (P.answers.working answer) S).mpr ⟨answer, rfl, observed⟩
  have back : (P.answers.working answer).backstep ≤ R.backstep + shift := by
    linarith [R.backstep_positive]
  have theta : S.controls.epsilon p = angle p :=
    (S.controls.epsilon_fixed 0 p).symm.trans (congrFun (numeric 0).2.2 p)
  obtain ⟨coupling, window', _, controlClock, packetClock, proxies, seam, origins⟩ :=
    TerminalWorkingPrefix.couple_prescribed_child Q a hp request requestAnglePos fresh prepared oldExact parentJoin0 joined N S exact certified
      tailCert successor advance back demand seamFit window joins expressions phase oldClock inherited
      (clockValuesAtMost_of_clockFree rates.clockFree 0) clock estimates.1 observed theta small
      (fun i => (numeric i).2.1.le) join0 joinBound
  let T : TerminalWorkingPrefix P.datum ⟨p.val + 1, hp⟩ (Function.update ell p a) :=
    ⟨P.answers.working answer, S, coupling, window', certified⟩
  exact ⟨N, T, rfl, exact, CofinalRoomAdvance.of_successor N successor rooms, controlClock, packetClock, proxies, seam, origins, strips, observed, numeric, listed, clock, charges⟩

set_option maxHeartbeats 4400000 in
/-- The measured child couples to the earlier prefix on the actual
word frame. The numerical current angle and side come from its reply. -/
theorem exists_coupledCutoffChild_of_recordedSuccessors
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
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
      NestedPrescribedCutoffSuccessorsWithRecords V near P D.pathSupply D.uniform_forward_anchors.rateConstant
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

/-- The measured child couples to the earlier prefix on the actual
word frame. The numerical current angle and side come from its reply. -/
theorem PreparedWindowWordFrame.exists_coupledCutoffChild_atNestedVector (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix P.datum p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := P.chart) (near := P.near) (growth := growth)
      R seamDemand p ell a hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles (P.answers.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.answers.working answer))
    (window : R.collarWindowConstant ≤ (P.answers.working answer).collarWindowConstant)
    (joins : (P.answers.working answer).retainedJoins = insert p R.retainedJoins)
    (precise : P.answers.PreciseAtWithCutoffs answer angle 0 0) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let clock := workingChildClockBound old 0 0 bound
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ Q : TerminalWorkingPrefix P.datum p ell, Q.request = R → parentReady Q → Q.source.Exact →
        ClockValuesAtMost Q.coupling.control.far.threshold old →
        ClockValuesAtMost Q.coupling.coupled.bounds.threshold old → ClockValuesAtMost Q.source.family.threshold 0 →
        WindowTrackedFamily P.chart P.near growth Q.source.family Q.source.evaluation →
        ∀ {O : StripTests n b ℕ} {box : Set (ComplexSpace n)},
          WindowTrackedPath P.chart P.near Q.source.family O box → box ⊆ (P.answers.admission answer).ordinary.larger →
          (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
          (∀ i j, j ∈ Q.request.retainedJoins → angle j = (Q.source.family.test i).geometry.epsilon j) →
          (∀ i j, j ∉ Q.request.retainedJoins → 2 * angle j ≤ (Q.source.family.test i).geometry.epsilon j) →
          (∀ i, (Q.source.family.test i).geometry.sideWeight + 1 ≤ weight) →
          (∀ i, power ≤ (Q.source.family.test i).geometry.sidePower) →
          ∃ (N : ℕ) (T : TerminalWorkingPrefix P.datum nextBand (Function.update ell p a)),
            T.request = P.answers.working answer ∧ T.source.Exact ∧
            CofinalRoomAdvance Q.source T.source N shift ∧
            ClockValuesAtMost T.coupling.control.far.threshold clock ∧
            ClockValuesAtMost T.coupling.coupled.bounds.threshold clock ∧
            (∀ hp, ClockValuesAtMost (T.coupling.control.inner_proxies hp).far.threshold clock ∧
              (T.coupling.control.inner_proxies hp).offset = 0) ∧
            PrecedingJoinSourceFloor T.coupling.coupled ((min (isolationRate a (angle p) δ κ / 2) 1) ^ 2) ∧
            WindowTrackedPath P.chart P.near T.source.family (O.reindex (fun i => i + N)) box ∧
            WindowTrackedFamily P.chart P.near growth T.source.family T.source.evaluation ∧
            (∀ i, (T.source.family.test i).geometry.sidePower = power ∧ (T.source.family.test i).geometry.sideWeight = weight ∧
              (T.source.family.test i).geometry.epsilon = angle) ∧
            (∃ t ∈ T.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
            ClockValuesAtMost T.source.family.threshold 0 := by
  exact exists_coupledCutoffChild_of_recordedSuccessors P.chart P.near P.datum P.answers
    answer before p ell a hp angle power sideFloor small lead0 requestAnglePos fresh demand seamFit window joins
    (PreparedWindowWordFrame.recordedCutoffContinuation P answer word angle angle0 capped lead power sideFloor low high precise)
    (PreparedWindowWordFrame.trackedCertificatesOnTails P)

#print axioms exists_coupledCutoffChild_of_recordedSuccessors
#print axioms PreparedWindowWordFrame.exists_coupledCutoffChild_atNestedVector
#print axioms PreparedWindowWordFrame.exists_coupledChild_atNestedVector

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
