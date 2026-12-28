import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalPreciseWorkingChild
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowPreciseSuccessorAtPower
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The precise bounded child coupling at its working cut

The selected daughter request fixes the advances and new source
precision before the certified strip family is chosen.
Source: 03-separation.tex:91–112,142–172,1065–1116,1211–1287,1335–1392.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 5500000 in
/-- The selected next answer and comparison rate are fixed before the
bounded family. The earlier-child estimates are read on its physical cut. -/
theorem exists_window_working_child_on_precise_answer_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (side : ℝ) (eps cap : Fin m → ℝ)
    (epsPosAll : ∀ j, 0 < eps j) (capPos : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.answers.working answer).retainedJoins, eps j ≤ (P.answers.working answer).maximumJoinEpsilon j)
    (ε κ : ℝ) (epsPos : 0 < ε) (kPos : 0 < κ)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (old earlier lead : ℝ) (lead0 : 0 ≤ lead) {σ : ℝ} (σ0 : 0 < σ)
    (prepare : P.answers.PreciseLaterAt answer
      (childRequestAt C (P.answers.working answer) p ell a requestAngle requestAnglePos) eps
        (fun j => min (cap j) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    ∃ (answer' : P.answers.Answer) (shift weight rate : ℝ), 0 ≤ shift ∧
      (childRequestAt C R p ell a requestAngle requestAnglePos).Refines (P.answers.working answer') ∧
      (P.answers.working answer').retainedJoins = insert p R.retainedJoins ∧ 0 < rate ∧
      (∀ j, (if j ∈ R.retainedJoins then eps j
        else min (min ((P.answers.working answer').maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)) ≤
          (P.answers.working answer').maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → P₀.source.Exact →
      σ ≤ P₀.coupling.coupled.sourcePrecision →
      (∀ i j, (P₀.source.family.test i).geometry.epsilon j = eps j) →
      (∀ i, (P₀.source.family.test i).geometry.sideWeight ≤ side) →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ U : WorkingEarlierUpgrades P₀ a,
      (∀ c (hc : c ∈ earlierChildSet C p ell a), ClockValuesAtMost (U c hc).far earlier) →
      (∀ c (hc : c ∈ earlierChildSet C p ell a), (U c hc).lead ≤ lead) →
      (∀ c (hc : c ∈ earlierChildSet C p ell a),
        2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision) →
      (∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) →
      ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        WindowTrackedPath V near P₀.source.family strip box → box ⊆ O₁.larger →
        WindowTrackedFamily V near growth P₀.source.family P₀.source.evaluation →
      ∀ power : ℝ, 2 < power → power ≤ V.power →
        (∀ i, power ≤ (P₀.source.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (P.answers.working answer'))
        (Q : UniformCoupling S' ⟨p.val + 1, hp⟩ (Function.update ell p a)),
        let W := P.answers.working answer'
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
        Q.coupled.sourcePrecision = childCouplingRate P₀.coupling.coupled.sourcePrecision S'.bounds.sourcePrecision
          S'.bounds.joinPrecision (isolationRate a (S'.geometry.epsilon p) δ κ) ∧
        rate ≤ Q.coupled.sourcePrecision ∧
        (∀ i, (S'.family.test i).geometry.sidePower =
          power) ∧
        ClockValuesAtMost S'.family.threshold 0 ∧ SelectedReplyEstimates S' ∧
        WindowTrackedPath V near S'.family (strip.reindex idx) box ∧ WindowTrackedFamily V near growth S'.family S'.evaluation ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((P₀.source.family.test (idx i)).geometry.room sign j).domain) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working answer
  let childReq := childRequestAt C R p ell a requestAngle requestAnglePos
  let extra j := min (cap j) ε
  obtain ⟨answer', shift, weight, source, join, shift0, pastLead, refines, compatible, _, joins, _, source0, join0, serve⟩ :=
    exists_window_successor_on_precise_answer_atPower (within := within) answer childReq O₁
      side lead eps extra epsPosAll (fun j => lt_min (capPos j) epsPos) keptEps prepare windowService backgrounds
  let angles' j := if j ∈ R.retainedJoins then eps j
    else min (min ((P.answers.working answer').maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have angle0 : 0 < angles' p := by
    dsimp [angles']
    split
    · exact epsPosAll p
    · exact lt_min (lt_min ((P.answers.working answer').maximumJoinEpsilon_positive p)
        (half_pos (epsPosAll p))) (lt_min (capPos p) epsPos)
  let rate := childCouplingRate σ source join (isolationRate a (angles' p) δ κ)
  have rate0 : 0 < rate := childCouplingRate_pos σ0 source0 join0 (isolationRate_pos angle0 hδ kPos)
  have capFits (j : Fin m) : angles' j ≤ (P.answers.working answer').maximumJoinEpsilon j := by
    dsimp [angles']
    split
    · next hj => exact (keptEps j hj).trans (compatible.2.1 j hj)
    · exact (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨answer', shift, weight, rate, shift0, refines, joins, rate0, capFits, ?_⟩
  intro P₀ req oldExact σLow oldAngles oldSide clock₀ bounds₀ familyClock U clocks leads small smallκ strip box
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
  obtain ⟨N, next, exact, _, successor, expressions, nextClock, phase, nextCert, receipts, replyPrecision, nextFamilyClock,
    nextStrip, nextHeld, sidePower, angles, sideWeight, inside, rates⟩ :=
    serve family strip box oldAngles oldSide tracked boxFit held familyClock oldRange power powerLow powerHigh powers
  let idx := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal idx cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail := ⟨answer, rfl, held.reindex idx⟩
  have chosenEps : next.controls.epsilon p ≤ ε := by
    rw [← next.controls.epsilon_fixed 0 p, angles 0 p, if_neg fresh]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have shiftPays : (P.answers.working answer').backstep ≤ R.backstep + shift := by
    linarith [R.backstep_nonnegative]
  have advance c hc : (P.answers.working answer').backstep + (U c hc).lead ≤ shift := by
    linarith [leads c hc]
  obtain ⟨coupling, window', childClock, childBounds, proxies, weightEq, precisionEq⟩ :=
    P₀.couple_selected_successor a hp U ε epsPos small oldExact N tailCert next requestAnglePos
      refines compatible joins chosenEps exact successor shiftPays advance expressions phase
      clock₀ bounds₀ (clockValuesAtMost_of_clockFree rates.clockFree 0) nextFamilyClock clocks
      receipts.1 weight (fun i => (sideWeight i).le) δ hδ hδtree κ kPos smallκ
  have angleEq : next.controls.epsilon p = angles' p :=
    (next.controls.epsilon_fixed 0 p).symm.trans (angles 0 p)
  have lower : rate ≤ coupling.coupled.sourcePrecision := by
    rw [precisionEq, angleEq]
    exact childCouplingRate_mono σLow replyPrecision.1 replyPrecision.2 le_rfl
  exact ⟨N, next, coupling, window', exact, nextCert, nextClock,
    fun i => ⟨(successor i).1, (successor i).2.1, (successor i).2.2.1⟩,
    childClock, childBounds, proxies, angles, sideWeight, weightEq, precisionEq, lower, sidePower, nextFamilyClock, receipts, nextStrip, nextHeld, inside⟩

#print axioms exists_window_working_child_on_precise_answer_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
