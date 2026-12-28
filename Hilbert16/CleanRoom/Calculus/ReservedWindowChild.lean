import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.ReservedWindowCalculationEdge
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalPreciseWorkingChild
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The next working prefix at the fitted child -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The exact answered child gives the next working prefix. The observed
working shift pays the leads of the already measured earlier children.
The isolation rate is computed on the actual selected contour.
Source: `03-separation.tex:1065–1136,1211–1287,1335–1427`; `04-calculus.tex:40–77`. -/
theorem TerminalWorkingPrefix.of_answeredChild
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : WorkingEarlierUpgrades P a) (ε κ δ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ)
    (small : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    (smallκ : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision)
    (gap : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (fitted : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines W)
    (joins : W.retainedJoins = insert p P.request.retainedJoins)
    (epsilon : S.geometry.epsilon p ≤ ε)
    (step : CalculationStep P.source S) (certified : D.uniform_forward_anchors.certified W S)
    (advance : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      W.backstep + (U c hc).lead ≤ (S.family.test 0).workingAnchor - (P.source.family.test 0).workingAnchor)
    (rates : SelectedRateEstimates S D.uniform_forward_anchors.growthBound) (reply : SelectedReplyEstimates S)
    {old own earlier : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold old)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold old)
    (ownClock : ClockValuesAtMost S.family.threshold own)
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a), ClockValuesAtMost (U c hc).far earlier) :
    ∃ Q : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p a),
      Q.request = W ∧ HEq Q.source S ∧
      let clock := workingChildClockBound old 0 own earlier
      ClockValuesAtMost Q.coupling.control.far.threshold clock ∧
      ClockValuesAtMost Q.coupling.coupled.bounds.threshold clock ∧
      (∀ h, ClockValuesAtMost (Q.coupling.control.inner_proxies h).far.threshold clock ∧
        (Q.coupling.control.inner_proxies h).offset = 0) ∧
      Q.coupling.coupled.sourcePrecision = childCouplingRate P.coupling.coupled.sourcePrecision
        S.bounds.sourcePrecision S.bounds.joinPrecision (isolationRate a (S.geometry.epsilon p) δ κ) := by
  obtain ⟨shift, _, backstep, moved⟩ := step.moves
  have anchor : (S.family.test 0).workingAnchor - (P.source.family.test 0).workingAnchor = shift := by
    rw [(moved 0).2.1, add_sub_cancel_left]
  obtain ⟨G, I, innerClock, boundsClock, rateEq⟩ :=
    exists_working_child_inputs_withRate D P a hp U ε hε small S requestAnglePos fitted
      step.later joins epsilon moved backstep (fun c hc => (advance c hc).trans_eq anchor)
      step.expressions (UniformHorizontalPhase.on_goodContours step.phase) oldClock parentClock
      (clockValuesAtMost_of_clockFree rates.clockFree 0) ownClock earlierClock reply.1 δ hδ gap κ hκ smallκ
  obtain ⟨_, _, _, _, _, _, window, _, _, below⟩ :=
    working_child_request_facts P a requestAngle requestAnglePos hp S fitted step.later joins
  obtain ⟨coupling, hG, childClock, _, proxies⟩ :=
    exists_uniform_terminal_control_atWorkingCut (D := D) S step.exactStates G I below innerClock
  refine ⟨⟨W, S, coupling, window, certified⟩, rfl, HEq.rfl, childClock, ?_, proxies, ?_⟩
  · change ClockValuesAtMost coupling.coupled.bounds.threshold _
    rwa [hG]
  · change coupling.coupled.sourcePrecision = _
    rw [hG, rateEq]

#print axioms TerminalWorkingPrefix.of_answeredChild

end Hilbert16.CleanRoom
