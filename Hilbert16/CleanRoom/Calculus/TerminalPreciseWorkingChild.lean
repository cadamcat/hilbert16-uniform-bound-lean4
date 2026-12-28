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
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Coupling the selected child on a working tail

The selected reply supplies the phase estimate on its good contours.
On the matched parent tail, the previously selected earlier children
retain their leads and their rates. The new control reads only this
working cut and the numerical data of the child.
Source: `03-separation.tex:91–112,270–294,1065–1136,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

set_option maxHeartbeats 4500000 in
/-- The selected bounded successor couples with the precision computed
from the actual input and reply. Its side bound is the one supplied by
the room service at that reply. -/
theorem TerminalWorkingPrefix.couple_selected_successor
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : WorkingEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    (oldExact : P.source.Exact) (N : ℕ)
    (tailCert : D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)))
    {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (refines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines W)
    (later : LaterRequestExtension P.request W)
    (joins : W.retainedJoins = insert p P.request.retainedJoins)
    (epsilon : S.geometry.epsilon p ≤ ε)
    (exact : S.Exact) {shift : ℝ}
    (successor : (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift S)
    (backstep : W.backstep ≤ P.request.backstep + shift)
    (advance : ∀ c (hc : c ∈ earlierChildSet C p ell a), W.backstep + (U c hc).lead ≤ shift)
    (expressions : ExpressionsKept P.source.family S.family)
    (phase : UniformGoodContourPhase S.family)
    {old new own earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold old)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold old)
    (newClock : ClockValuesAtMost S.bounds.threshold new)
    (ownClock : ClockValuesAtMost S.family.threshold own)
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a), ClockValuesAtMost (U c hc).far earlier)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (side : ℝ) (sideBound : ∀ i, (S.family.test i).geometry.sideWeight ≤ side)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ Q : UniformCoupling S ⟨p.val + 1, hp⟩ (Function.update ell p a),
      let v := workingChildClockBound old new own earlier
      2 ≤ W.collarWindowConstant ∧
      ClockValuesAtMost Q.control.far.threshold v ∧ ClockValuesAtMost Q.coupled.bounds.threshold v ∧
      (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold v ∧
        (Q.control.inner_proxies hp).offset = 0) ∧ Q.control.sideWeight = side ∧
      Q.coupled.sourcePrecision = childCouplingRate P.coupling.coupled.sourcePrecision
        S.bounds.sourcePrecision S.bounds.joinPrecision (isolationRate a (S.geometry.epsilon p) δ κ) := by
  let idx (i : ℕ) := i + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := P.source.reindexCofinal idx cofinal
  obtain ⟨B, request, source, control, bounds, precision⟩ := P.exists_on_cofinal_withRate oldExact idx cofinal tailCert
  rcases B with ⟨R, family, coupled, window, certified⟩
  dsimp only at request
  subst R
  dsimp only at source
  have sameTail : family = tail := eq_of_heq source
  subst family
  let B : TerminalWorkingPrefix D p ell := ⟨P.request, tail, coupled, window, certified⟩
  have history i : (P.member (idx i)).history = (B.member i).history := by
    rw [P.coupling.history (idx i), B.coupling.history i]
    rfl
  have boundsTail : B.coupling.coupled.bounds.threshold = P.coupling.coupled.bounds.threshold := bounds
  have onTail (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) :=
    WorkingChildUpgrade.exists_on_cofinal (A := P) (B := B) (U c hc) idx (fun _ => rfl) (fun _ => rfl)
      (fun _ mem => mem) history boundsTail
  choose kept rate angle far lead using onTail
  obtain ⟨G, I, innerClock, boundsClock, rateEq⟩ :=
    exists_working_child_inputs_withRate D B a hp kept ε hε
      (fun c hc => by rw [angle c hc, rate c hc]; exact hsmall c hc)
      S requestAnglePos refines later joins epsilon successor backstep
      (fun c hc => by rw [lead c hc]; exact advance c hc)
      expressions phase
      (control.symm ▸ oldClock) (bounds.symm ▸ parentClock) newClock ownClock
      (fun c hc => by rw [far c hc]; exact earlierClock c hc) losses δ hδ hδtree κ hκ
      (fun c hc => by rw [rate c hc]; exact hκU c hc)
  obtain ⟨_, _, _, _, _, _, nextWindow, _, _, below⟩ :=
    working_child_request_facts B a requestAngle requestAnglePos hp S refines later joins
  obtain ⟨coupling, hG, childClock, _, proxies⟩ :=
    exists_uniform_terminal_control_atWorkingCut (D := D) S exact G I below innerClock
  let weighted : CoupledQuantitativeControl coupling.coupled :=
    { coupling.control with sideWeight := side, side_weight_bound := sideBound }
  let Q : UniformCoupling S ⟨p.val + 1, hp⟩ (Function.update ell p a) :=
    { coupling with control := weighted }
  refine ⟨Q, nextWindow, childClock, ?_, proxies, rfl, ?_⟩
  · change ClockValuesAtMost coupling.coupled.bounds.threshold _
    rwa [hG]
  · change coupling.coupled.sourcePrecision = _
    have same : B.coupling.coupled.sourcePrecision = P.coupling.coupled.sourcePrecision := precision
    rw [hG, rateEq, same]

#print axioms TerminalWorkingPrefix.couple_selected_successor

end Hilbert16.CleanRoom
