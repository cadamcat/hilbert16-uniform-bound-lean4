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
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The chosen child on its prepared successor

Source: `03-separation.tex:91–112,1065–1116,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} (P : PreparedTerminalSuccessors D)

set_option maxHeartbeats 5500000 in
/-- The selected next answer provides one shift for all inputs. Its
common clock cap uses the inherited threshold and the earlier upgrades'
thresholds. Its working cut pays their leads. The reply retains the same ordinary strips and marks. -/
theorem childAtWorkingCut
    (answer : P.Answer) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (extension : let R := P.request answer
      LaterRequestExtension R (childRequestAt C R p ell a requestAngle requestAnglePos))
    (fit : let R := P.request answer
      OrdinaryRoomFits C R (childRequestAt C R p ell a requestAngle requestAnglePos))
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (old earlier lead : ℝ) (lead0 : 0 ≤ lead) :
    let R := P.request answer
    ∃ (answer' : P.Answer) (shift : ℝ), 0 ≤ shift ∧
      (childRequestAt C R p ell a requestAngle requestAnglePos).Refines (P.request answer') ∧
      (P.request answer').retainedJoins = insert p R.retainedJoins ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → P₀.source.Exact →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ U : WorkingEarlierUpgrades P₀ a,
      (∀ c (hc : c ∈ earlierChildSet C p ell a), ClockValuesAtMost (U c hc).far earlier) →
      (∀ c (hc : c ∈ earlierChildSet C p ell a), (U c hc).lead ≤ lead) →
      ∀ ε κ : ℝ, 0 < ε → 0 < κ →
      (∀ c (hc : c ∈ earlierChildSet C p ell a),
        2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision) →
      (∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) →
      (∀ h : P₀.request = P.request answer, P.admits answer (h ▸ P₀.source)) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (P.request answer'))
        (Q : UniformCoupling S' ⟨p.val + 1, hp⟩ (Function.update ell p a)),
        let W := P.request answer'
        let idx := fun q : ℕ => q + N
        let v := workingChildClockBound old 0 0 earlier
        2 ≤ W.collarWindowConstant ∧ S'.Exact ∧ D.uniform_forward_anchors.certified W S' ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        (∀ i, SamePacketPath (P₀.source.family.test (idx i)) (S'.family.test i) ∧
          (S'.family.test i).workingAnchor = (P₀.source.family.test (idx i)).workingAnchor + shift ∧
          (S'.evaluation i).lift = (P₀.source.evaluation (idx i)).lift) ∧
        ClockValuesAtMost Q.control.far.threshold v ∧ ClockValuesAtMost Q.coupled.bounds.threshold v ∧
        (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold v ∧ (Q.control.inner_proxies hp).offset = 0) ∧
        (∀ i j, (S'.family.test i).geometry.epsilon j ≤ (P₀.source.family.test (idx i)).geometry.epsilon j) ∧
        (∀ i, (S'.family.test i).geometry.epsilon p ≤ cap p) ∧
        ClockValuesAtMost S'.family.threshold 0 ∧ SelectedReplyEstimates S' ∧ P.admits answer' S' ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((P₀.source.family.test (idx i)).geometry.room sign j).domain) := by
  dsimp only
  let R := P.request answer
  let childReq := childRequestAt C R p ell a requestAngle requestAnglePos
  obtain ⟨answer', shift, shift0, pastLead, refines, compatible, _, joins, _, serve⟩ :=
    P.nextBeyond answer childReq lead extension rfl fit
  refine ⟨answer', shift, shift0, refines, joins, ?_⟩
  intro P₀ req oldExact clock₀ bounds₀ familyClock U clocks leads ε κ epsPos kPos small smallκ prepared
    cap capPos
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
  let extra j := min (cap j) ε
  obtain ⟨N, next, nextHeld, exact, _, successor, expressions, nextClock, phase, receipts, rates, nextFamilyClock,
    angles, freshAngles, inside⟩ :=
    serve extra (fun j => lt_min (capPos j) epsPos) family (prepared rfl) familyClock
  have nextCert := P.certified answer' next nextHeld
  let idx := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal idx cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail := P.certified answer tail (P.tail answer family (prepared rfl) N)
  obtain ⟨Ptail, reqTail, tailSource, tailClock, tailBounds⟩ :=
    TerminalWorkingPrefix.exists_on_cofinal P₀ oldExact idx cofinal tailCert
  rcases Ptail with ⟨Rtail, tailFamily, tailCoupled, tailWindow, tailKept⟩
  dsimp only at reqTail
  subst Rtail
  dsimp only at tailSource
  have sameTail : tailFamily = tail := eq_of_heq tailSource
  subst tailFamily
  let QP : TerminalWorkingPrefix D p ell :=
    ⟨R, tail, tailCoupled, tailWindow, tailKept⟩
  have onHistory q : (P₀.member (idx q)).history = (QP.member q).history := by
    rw [P₀.coupling.history (idx q), QP.coupling.history q]
    rfl
  have tailClock' : QP.coupling.control.far.threshold = P₀.coupling.control.far.threshold := tailClock
  have tailBounds' : QP.coupling.coupled.bounds.threshold = P₀.coupling.coupled.bounds.threshold := tailBounds
  have earlierOnTail (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) :=
    Hilbert16.CleanRoom.WorkingChildUpgrade.exists_on_cofinal (A := P₀) (B := QP) (U c hc) idx
      (fun _ => rfl) (fun _ => rfl) (fun _ mem => mem)
    onHistory tailBounds'
  choose earlierU prec angle far leadOnTail using earlierOnTail
  have chosenEps : next.controls.epsilon p ≤ ε := by
    rw [← next.controls.epsilon_fixed 0 p]
    exact (freshAngles 0 p fresh).trans (min_le_right _ _)
  have earlierSmall c hc : 2 * ε ≤ (earlierU c hc).epsilon ∧ 4 * (a - c) * ε ≤ (earlierU c hc).precision := by
    rw [angle c hc, prec c hc]
    exact small c hc
  have clockTail : ClockValuesAtMost QP.coupling.control.far.threshold old := tailClock'.symm ▸ clock₀
  have boundsTail : ClockValuesAtMost QP.coupling.coupled.bounds.threshold old := tailBounds'.symm ▸ bounds₀
  have shiftPays : (P.request answer').backstep ≤ R.backstep + shift := by
    linarith [R.backstep_nonnegative]
  have advance c hc : (P.request answer').backstep + (earlierU c hc).lead ≤ shift := by
    rw [leadOnTail c hc]
    linarith [leads c hc]
  have earlierClocks c hc : ClockValuesAtMost (earlierU c hc).far earlier := by
    rw [far c hc]
    exact clocks c hc
  obtain ⟨G, I, innerClock, boundsClock⟩ :=
    exists_working_child_inputs D QP a hp earlierU ε epsPos earlierSmall next requestAnglePos
      refines compatible joins chosenEps successor shiftPays advance expressions phase clockTail boundsTail
      (clockValuesAtMost_of_clockFree rates.clockFree 0) nextFamilyClock earlierClocks receipts.1 δ hδ hδtree κ kPos
      (fun c hc => by rw [prec c hc]; exact smallκ c hc)
  obtain ⟨_, _, _, _, _, _, window', _, _, below⟩ :=
    working_child_request_facts QP a requestAngle requestAnglePos hp next refines compatible joins
  obtain ⟨coupling, hG, childClock, _, proxies⟩ :=
    exists_uniform_terminal_control_atWorkingCut next exact G I below innerClock
  have childBounds : ClockValuesAtMost coupling.coupled.bounds.threshold
      (workingChildClockBound old 0 0 earlier) := hG.symm ▸ boundsClock
  exact ⟨N, next, coupling, window', exact, nextCert, nextClock,
    fun i => ⟨(successor i).1, (successor i).2.1, (successor i).2.2.1⟩,
    childClock, childBounds, proxies, angles, fun i => (freshAngles i p fresh).trans (min_le_left _ _),
    nextFamilyClock, receipts, nextHeld, inside⟩

#print axioms childAtWorkingCut

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
