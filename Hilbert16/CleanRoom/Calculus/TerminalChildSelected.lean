import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalReplyClock
import Hilbert16.CleanRoom.Calculus.TerminalSelectedControl
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.UniformChildFacts
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The child prefix on its exact selected successor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One numerical cap controls the child packet threshold, the late
coupling threshold, and the holomorphic proxies at every inner band. -/
def selectedChildClockBound (old offset shift backstep earlier : ℝ) : ℝ :=
  max (childCouplingClockBound old (offset + shift - backstep) 0 offset shift backstep earlier)
    (offset + shift + 1)

set_option maxHeartbeats 2400000 in
/-- The selected child request and its received estimates give the next
uniform prefix on those exact histories.
Source: `03-separation.tex:91–112,270–294,1065–1116,1211–1287,1335–1392`. -/
theorem exists_uniform_child_prefix_on_reply (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : UniformEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R' : PacketRequest m n k b} (S : ControlledHistoryFamily D R')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (refines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R')
    (later : LaterRequestExtension P.request R')
    (joins : R'.retainedJoins = insert p P.request.retainedJoins)
    (epsilon : S.geometry.epsilon p ≤ ε)
    (exact : S.Exact) (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (certified : D.uniform_forward_anchors.certified R' S)
    {shift : ℝ} (shiftNonneg : 0 ≤ shift) (rel : P.source.Successor shift S)
    (expressions : ExpressionsKept P.source.family S.family) (phase : UniformHorizontalPhase S.family)
    {offset old earlier : ℝ} (offsetNonneg : 0 ≤ offset)
    (anchor : ∀ q, (P.source.family.test q).workingAnchor ≤ (P.source.family.test q).path.anchor + offset)
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold old)
    (parentClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold old)
    (ownClock : ClockValuesAtMost S.family.threshold 0)
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a), clockValue (U c hc).far ≤ earlier)
    (reply : SelectedReplyEstimates S)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ (Q : UniformCoupling S ⟨p.val + 1, hp⟩ (Function.update ell p a)),
      let v := selectedChildClockBound old offset shift R'.backstep earlier
      ∃ (next : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p a)),
        next.request = R' ∧ HEq next.source S ∧ HEq next.coupling Q ∧
        ClockValuesAtMost Q.control.far.threshold v ∧
        ClockValuesAtMost Q.coupled.bounds.threshold v ∧
        (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold v ∧
          (Q.control.inner_proxies hp).offset = 0) := by
  have offset' q : (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + (offset + shift) := by
    rcases rel q with ⟨path, atAnchor, _, _⟩
    rw [atAnchor, ← path.2.2.2.2.1]
    linarith [anchor q]
  obtain ⟨losses, far, common, ready⟩ := reply
  have newClock := clockValuesAtMost_of_forwardTargets S.forward common ready offset'
  obtain ⟨G, I, innerClock, boundsClock⟩ :=
    exists_uniform_child_inputs_recoupled D P a hp U ε hε hsmall S requestAnglePos refines later joins epsilon
      shiftNonneg rel expressions phase anchor oldClock parentClock newClock ownClock earlierClock losses δ hδ hδtree κ hκ hκU
  obtain ⟨_, _, _, _, _, _, window, _, _, below⟩ :=
    uniform_child_request_facts P a requestAngle requestAnglePos hp S refines later joins
  obtain ⟨coupling, hG, controlClock, _, proxies⟩ := exists_uniform_terminal_control_on_reply S exact G I
    below clock (add_nonneg offsetNonneg shiftNonneg) offset' ownClock innerClock
  let next : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p a) :=
    ⟨R', S, coupling, window, clock, ⟨offset + shift, offset'⟩, certified⟩
  refine ⟨coupling, next, rfl, HEq.rfl, HEq.rfl, controlClock, ?_, ?_⟩
  · rw [hG]
    exact boundsClock.mono (le_max_left _ _)
  · intro j
    exact ⟨(proxies j).1.mono (le_max_left _ _), (proxies j).2⟩

#print axioms exists_uniform_child_prefix_on_reply

end Hilbert16.CleanRoom
