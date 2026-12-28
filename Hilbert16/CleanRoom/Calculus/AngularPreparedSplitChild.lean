import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCouplePreparedOrigins
import Hilbert16.CleanRoom.Calculus.AngularIsolationWithRemainder
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The prepared child with a split collar remainder

The next working reply supplies its literal tests, source charges and
threshold. The fresh seam uses the child terms on those same tests.
Source: 03-separation.tex:959–1115,1335–1427; 04-calculus.tex:504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}


/-- At the actual successor collar, the finite earlier upgrades can be
read from the cofinal parent, with their original clocks and marks. -/
def PreparedSuccessorCollarControl (R Q : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a : ℝ) (hp : p.val + 1 < m) (ε δ κ earlier lead : ℝ)
    (parentReady : TerminalWorkingPrefix D p ell → Prop) : Prop :=
  ∀ (P₀ : TerminalWorkingPrefix D p ell), P₀.request = R → parentReady P₀ → P₀.source.Exact →
    ∀ (N : ℕ) {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W) {shift : ℝ},
      W.backstep + lead ≤ shift →
      (P₀.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift S →
      D.uniform_forward_anchors.certified P₀.request
        (P₀.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)) →
      ExpressionsKept P₀.source.family S.family →
      ClockValuesAtMost S.bounds.threshold 0 → ClockValuesAtMost S.family.threshold 0 →
      S.Exact → D.uniform_forward_anchors.certified W S → Q.Refines W →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation →
      WorkingCutNewJoinError S p ell a hp δ κ (max (max 0 0) earlier)

set_option maxHeartbeats 5500000 in
/-- At the selected answer the child keeps the actual original charges.
Its seam precision uses the separately controlled collar terms. -/
theorem exists_preparedWorkingChildOnWithRemainder
    (P : PreparedScalarAnswers V.carrier C growth)
    (certify : P.CertifiesTracked D near)
    (answer answer' : P.Answer) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (side : ℝ) (eps cap : Fin m → ℝ)
    (epsPosAll : ∀ j, 0 < eps j) (capPos : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (ε κ : ℝ) (epsPos : 0 < ε) (kPos : 0 < κ)
    (δ : ℝ) (hδ : 0 < δ)
    (old earlier lead : ℝ) (lead0 : 0 ≤ lead) {parentJoin : ℝ} (parentJoin0 : 0 < parentJoin)
    (parentReady : TerminalWorkingPrefix D p ell → Prop)
    (freshJoin : PreparedSuccessorCollarControl (V := V) (near := near) (growth := growth)
      (P.working answer) (childRequestAt C (P.working answer) p ell a requestAngle requestAnglePos)
      p ell a hp ε δ κ earlier lead parentReady)
    {charge : PacketAtom C → ℝ} (source join : ℝ)
    (chooseNext : P.PreciseSuccessorOnWithCharges D.pathSupply D.uniform_forward_anchors.rateConstant answer answer'
      (childRequestAt C (P.working answer) p ell a requestAngle requestAnglePos) O₁ side lead source join
        eps (fun j => min (cap j) ε) near charge) :
    let R := P.working answer
    let W := P.working answer'
    let angles' j := if j ∈ R.retainedJoins then eps j
      else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)
    let rate := min (min parentJoin join / 4) (isolationRate a (angles' p) δ κ)
    ∃ (shift weight : ℝ), 0 ≤ shift ∧
      (childRequestAt C R p ell a requestAngle requestAnglePos).Refines (P.working answer') ∧
      (P.working answer').retainedJoins = insert p R.retainedJoins ∧ 0 < rate ∧
      (∀ j, (if j ∈ R.retainedJoins then eps j
        else min (min ((P.working answer').maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)) ≤
          (P.working answer').maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → parentReady P₀ → P₀.source.Exact →
      (∀ i sign, parentJoin ≤ (P₀.coupling.coupled.packet i sign).joinPrecision) →
      (∀ i j, (P₀.source.family.test i).geometry.epsilon j = eps j) →
      (∀ i, (P₀.source.family.test i).geometry.sideWeight ≤ side) →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        WindowTrackedPath V near P₀.source.family strip box → box ⊆ O₁.larger →
        WindowTrackedFamily V near growth P₀.source.family P₀.source.evaluation →
      ∀ power : ℝ, 2 < power → power ≤ V.power →
        (∀ i, power ≤ (P₀.source.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (P.working answer'))
        (Q : UniformCoupling S' ⟨p.val + 1, hp⟩ (Function.update ell p a)),
        let W := P.working answer'
        let idx := fun q : ℕ => q + N
        let v := workingChildClockBound old 0 0 earlier
        2 ≤ W.collarWindowConstant ∧ S'.Exact ∧ D.uniform_forward_anchors.certified W S' ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        (∀ i, SamePacketPath (P₀.source.family.test (idx i)) (S'.family.test i) ∧
          (S'.family.test i).workingAnchor = (P₀.source.family.test (idx i)).workingAnchor + shift ∧
          (S'.evaluation i).lift = (P₀.source.evaluation (idx i)).lift) ∧
        ClockValuesAtMost Q.control.far.threshold v ∧ ClockValuesAtMost Q.coupled.bounds.threshold v ∧
        (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold v ∧ (Q.control.inner_proxies hp).offset = 0) ∧
        (∀ i j, (S'.family.test i).geometry.epsilon j =
          if j ∈ R.retainedJoins then eps j
          else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)) ∧
        (∀ i, (S'.family.test i).geometry.sideWeight = weight) ∧ Q.control.sideWeight = weight ∧
        (∀ i sign, rate ≤ (Q.coupled.packet i sign).joinPrecision) ∧
        (∀ i sign q,
          let j := (Q.coupled.packet i sign).sourceBand q
          PieceSourceOrigin S'.bounds i sign j
            ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩ ((Q.coupled.packet i sign).source q) ∨
          (min (rate / 2) 1) ^ 2 ≤ ((Q.coupled.packet i sign).source q).precision *
            ((Q.coupled.packet i sign).source q).costLower) ∧
        (∀ i, (S'.family.test i).geometry.sidePower =
          power) ∧
        ClockValuesAtMost S'.family.threshold 0 ∧ SelectedReplyEstimates S' ∧
        WindowTrackedPath V near S'.family (strip.reindex idx) box ∧ WindowTrackedFamily V near growth S'.family S'.evaluation ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((P₀.source.family.test (idx i)).geometry.room sign j).domain) ∧
        HasAtomSourceCharge S'.bounds.toUniformPacketBounds charge := by
  dsimp only
  let R := P.working answer
  let childReq := childRequestAt C R p ell a requestAngle requestAnglePos
  let extra j := min (cap j) ε
  obtain ⟨shift, weight, shift0, pastLead, refines, compatible, _, joins, _, source0, join0, serve⟩ := chooseNext
  let angles' j := if j ∈ R.retainedJoins then eps j
    else min (min ((P.working answer').maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have angle0 : 0 < angles' p := by
    dsimp [angles']
    split
    · exact epsPosAll p
    · exact lt_min (lt_min ((P.working answer').maximumJoinEpsilon_positive p)
        (half_pos (epsPosAll p))) (lt_min (capPos p) epsPos)
  let rate := min (min parentJoin join / 4) (isolationRate a (angles' p) δ κ)
  have isolation0 : 0 < isolationRate a (angles' p) δ κ := by
    unfold isolationRate
    have budget0 : 0 < childBudget a - a := by
      unfold childBudget
      linarith [le_max_left a 0]
    exact lt_min (mul_pos budget0 (by positivity)) (lt_min (by positivity) kPos)
  have rate0 : 0 < rate := lt_min (div_pos (lt_min parentJoin0 join0) (by norm_num)) isolation0
  have capFits (j : Fin m) : angles' j ≤ (P.working answer').maximumJoinEpsilon j := by
    dsimp [angles']
    split
    · next hj => exact (keptEps j hj).trans (compatible.2.1 j hj)
    · exact (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨shift, weight, shift0, refines, joins, rate0, capFits, ?_⟩
  intro P₀ req preparedParent oldExact parentJoined oldAngles oldSide clock₀ bounds₀ familyClock strip box
    tracked boxFit held power powerLow powerHigh powers
  rcases P₀ with ⟨Rold, family, coupled, window, certified⟩
  dsimp only at req
  subst Rold
  let P₀ : TerminalWorkingPrefix D p ell := ⟨R, family, coupled, window, certified⟩
  have fresh : p ∉ R.retainedJoins := by
    intro used
    have readState : (D.pathSupply.state (P₀.member 0).history).request = R := by
      rw [P₀.coupling.history 0, P₀.source.request 0]
    rw [← readState] at used
    exact (lt_irrefl p) ((P₀.member 0).no_later_joins p used)
  have oldRange i sign j z (here : z ∈ ((family.family.test i).geometry.room sign j).domain) :
      (family.family.test i).ordinary.value z ∈ childReq.ordinary.larger := by
    refine ((family.family.test i).full_ordinary_range sign j z here ?_).2
    rw [← (family.family.test i).geometry_backstep, ← (family.family.test i).geometry.common_start sign j]
    exact here.1.le
  obtain ⟨N, next, exact, _, successor, expressions, nextClock, phase, receipts, replyPrecision, nextFamilyClock,
    nextStrip, nextHeld, sidePower, angles, sideWeight, inside, rates, charges⟩ :=
    serve family strip box oldAngles oldSide tracked boxFit held familyClock oldRange power powerLow powerHigh powers
  let idx := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal idx cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail :=
    (certify R tail).mpr ⟨answer, rfl, held.reindex idx⟩
  have nextCert : D.uniform_forward_anchors.certified (P.working answer') next :=
    (certify (P.working answer') next).mpr ⟨answer', rfl, nextHeld⟩
  have chosenEps : next.controls.epsilon p ≤ ε := by
    rw [← next.controls.epsilon_fixed 0 p, angles 0 p, if_neg fresh]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have shiftPays : (P.working answer').backstep ≤ R.backstep + shift := by
    linarith [R.backstep_nonnegative]
  have smallAngle (i : ℕ) : (next.family.test i).geometry.epsilon p ≤ ε :=
    (next.controls.epsilon_fixed i p).le.trans chosenEps
  have joinError := freshJoin P₀ rfl preparedParent oldExact N next pastLead successor tailCert expressions
    (clockValuesAtMost_of_clockFree rates.clockFree 0) nextFamilyClock exact nextCert refines smallAngle nextHeld
  obtain ⟨coupling, window', childClock, childBounds, proxies, weightEq, _, joinExact, origins⟩ :=
    P₀.couple_selected_successor_with_newJoin a hp parentJoin0 parentJoined oldExact N tailCert next requestAnglePos
      refines compatible joins exact successor shiftPays expressions phase
      clock₀ bounds₀ (clockValuesAtMost_of_clockFree rates.clockFree 0) nextFamilyClock
      receipts.1 weight (fun i => (sideWeight i).le) δ κ joinError
  have angleEq : next.controls.epsilon p = angles' p :=
    (next.controls.epsilon_fixed 0 p).symm.trans (angles 0 p)
  let actualRate := min (min parentJoin next.bounds.joinPrecision / 4)
    (isolationRate a (next.controls.epsilon p) δ κ)
  have lower : rate ≤ actualRate := by
    change min (min parentJoin join / 4) (isolationRate a (angles' p) δ κ) ≤
      min (min parentJoin next.bounds.joinPrecision / 4) (isolationRate a (next.controls.epsilon p) δ κ)
    rw [angleEq]
    exact min_le_min (div_le_div_of_nonneg_right (min_le_min le_rfl replyPrecision.2) (by norm_num)) le_rfl
  have seamFloor : (min (rate / 2) 1) ^ 2 ≤ (min (actualRate / 2) 1) ^ 2 := by
    apply pow_le_pow_left₀ (le_min (by positivity) (by norm_num))
    exact min_le_min (div_le_div_of_nonneg_right lower (by norm_num)) le_rfl
  refine ⟨N, next, coupling, window', exact, nextCert, nextClock,
    fun i => ⟨(successor i).1, (successor i).2.1, (successor i).2.2.1⟩,
    childClock, childBounds, proxies, angles, sideWeight, weightEq,
    fun i sign => lower.trans_eq (joinExact i sign).symm,
    ?_, sidePower, nextFamilyClock, receipts, nextStrip, nextHeld, inside, charges⟩
  intro i sign q
  rcases origins i sign q with original | seam
  · exact Or.inl original
  · exact Or.inr (seamFloor.trans seam)

set_option maxHeartbeats 5500000 in
/-- At the selected answer the child keeps the actual original charges.
Its seam precision uses the separately controlled collar terms. -/
theorem exists_preparedWorkingChildWithRemainder
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessorsWithCharges D near)
    (certify : P.CertifiesTracked D near)
    (answer : P.Answer) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (side : ℝ) (eps cap : Fin m → ℝ)
    (epsPosAll : ∀ j, 0 < eps j) (capPos : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (ε κ : ℝ) (epsPos : 0 < ε) (kPos : 0 < κ)
    (δ : ℝ) (hδ : 0 < δ)
    (old earlier lead : ℝ) (lead0 : 0 ≤ lead) {parentJoin : ℝ} (parentJoin0 : 0 < parentJoin)
    (freshJoin : ∀ {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W), S.Exact →
      D.uniform_forward_anchors.certified W S → (childRequestAt C (P.working answer) p ell a requestAngle requestAnglePos).Refines W →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation →
      WorkingCutNewJoinError S p ell a hp δ κ (max (max 0 0) earlier))
    {charge : PacketAtom C → ℝ} (prepare : P.PreciseLaterAtWithCharges answer
      (childRequestAt C (P.working answer) p ell a requestAngle requestAnglePos) eps
        (fun j => min (cap j) ε) charge) :
    let R := P.working answer
    ∃ (answer' : P.Answer) (shift weight rate : ℝ), 0 ≤ shift ∧
      (childRequestAt C R p ell a requestAngle requestAnglePos).Refines (P.working answer') ∧
      (P.working answer').retainedJoins = insert p R.retainedJoins ∧ 0 < rate ∧
      (∀ j, (if j ∈ R.retainedJoins then eps j
        else min (min ((P.working answer').maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)) ≤
          (P.working answer').maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → P₀.source.Exact →
      (∀ i sign, parentJoin ≤ (P₀.coupling.coupled.packet i sign).joinPrecision) →
      (∀ i j, (P₀.source.family.test i).geometry.epsilon j = eps j) →
      (∀ i, (P₀.source.family.test i).geometry.sideWeight ≤ side) →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        WindowTrackedPath V near P₀.source.family strip box → box ⊆ O₁.larger →
        WindowTrackedFamily V near growth P₀.source.family P₀.source.evaluation →
      ∀ power : ℝ, 2 < power → power ≤ V.power →
        (∀ i, power ≤ (P₀.source.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (P.working answer'))
        (Q : UniformCoupling S' ⟨p.val + 1, hp⟩ (Function.update ell p a)),
        let W := P.working answer'
        let idx := fun q : ℕ => q + N
        let v := workingChildClockBound old 0 0 earlier
        2 ≤ W.collarWindowConstant ∧ S'.Exact ∧ D.uniform_forward_anchors.certified W S' ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        (∀ i, SamePacketPath (P₀.source.family.test (idx i)) (S'.family.test i) ∧
          (S'.family.test i).workingAnchor = (P₀.source.family.test (idx i)).workingAnchor + shift ∧
          (S'.evaluation i).lift = (P₀.source.evaluation (idx i)).lift) ∧
        ClockValuesAtMost Q.control.far.threshold v ∧ ClockValuesAtMost Q.coupled.bounds.threshold v ∧
        (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold v ∧ (Q.control.inner_proxies hp).offset = 0) ∧
        (∀ i j, (S'.family.test i).geometry.epsilon j =
          if j ∈ R.retainedJoins then eps j
          else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)) ∧
        (∀ i, (S'.family.test i).geometry.sideWeight = weight) ∧ Q.control.sideWeight = weight ∧
        (∀ i sign, rate ≤ (Q.coupled.packet i sign).joinPrecision) ∧
        (∀ i sign q,
          let j := (Q.coupled.packet i sign).sourceBand q
          PieceSourceOrigin S'.bounds i sign j
            ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩ ((Q.coupled.packet i sign).source q) ∨
          (min (rate / 2) 1) ^ 2 ≤ ((Q.coupled.packet i sign).source q).precision *
            ((Q.coupled.packet i sign).source q).costLower) ∧
        (∀ i, (S'.family.test i).geometry.sidePower =
          power) ∧
        ClockValuesAtMost S'.family.threshold 0 ∧ SelectedReplyEstimates S' ∧
        WindowTrackedPath V near S'.family (strip.reindex idx) box ∧ WindowTrackedFamily V near growth S'.family S'.evaluation ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((P₀.source.family.test (idx i)).geometry.room sign j).domain) ∧
        HasAtomSourceCharge S'.bounds.toUniformPacketBounds charge := by
  dsimp only
  let childReq := childRequestAt C (P.working answer) p ell a requestAngle requestAnglePos
  obtain ⟨answer', shift, weight, source, join, serve⟩ :=
    chooseNext answer childReq O₁ side lead eps _ epsPosAll (fun j => lt_min (capPos j) epsPos)
      keptEps charge prepare
  have serveOn : P.PreciseSuccessorOnWithCharges D.pathSupply D.uniform_forward_anchors.rateConstant answer answer'
      childReq O₁ side lead source join eps (fun j => min (cap j) ε) near charge :=
    ⟨shift, weight, serve⟩
  let θ := if p ∈ (P.working answer).retainedJoins then eps p
    else min (min ((P.working answer').maximumJoinEpsilon p) (eps p / 2)) (min (cap p) ε)
  let rate := min (min parentJoin join / 4) (isolationRate a θ δ κ)
  obtain ⟨shift, weight, shift0, refines, joins, rate0, capFits, serveOn⟩ :=
    exists_preparedWorkingChildOnWithRemainder P certify
    answer answer' p ell a hp O₁ requestAngle requestAnglePos side eps cap epsPosAll capPos keptEps ε κ epsPos kPos
    δ hδ old earlier lead lead0 parentJoin0 (fun _ => True) (by
      intro _ _ _ _ _ _ S _ _ _ _ _ _ _ exact certified refines angles tracked
      exact freshJoin S exact certified refines angles tracked) source join serveOn
  exact ⟨answer', shift, weight, rate, shift0, refines, joins, rate0, capFits,
    fun parent req => serveOn parent req trivial⟩

#print axioms exists_preparedWorkingChildWithRemainder

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
