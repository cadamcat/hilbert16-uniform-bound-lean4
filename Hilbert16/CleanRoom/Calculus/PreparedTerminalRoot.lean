import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalReplyClock
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The root prefix on the prepared successor

Source: `03-separation.tex:91–112,270–294,1211–1224,1335–1354`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} (P : PreparedTerminalSuccessors D)

set_option maxHeartbeats 3500000 in
/-- The selected root answer and its shift are fixed before the input
family. At that shift the root coupling uses the bounds of the actual
reply, with the working-anchor offset as their clock cap.
Source: `03-separation.tex:91–112,270–294,1211–1224,1335–1354`. -/
theorem root (a : P.Answer) (ell : Space m)
    (joinless : (P.request a).retainedJoins = ∅)
    (domains : ∀ U, PacketRequest.NewItemDomain C (P.request a)
      (firstLeafRootRequest F (P.request a) ell) U →
      closure (P.request a).ordinary.larger ⊆ U) :
    let R := P.request a
    ∃ (a' : P.Answer) (shift : ℝ), 0 ≤ shift ∧
      (firstLeafRootRequest F R ell).Refines (P.request a') ∧
      (P.request a').retainedJoins = ∅ ∧
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∀ (old : ControlledHistoryFamily D R), (∀ i, (old.family.test i).path.anchor = (old.family.test i).workingAnchor) →
        ClockValuesAtMost old.family.threshold 0 →
      P.admits a old →
      ∃ (N : ℕ) (next : ControlledHistoryFamily D (P.request a'))
        (coupling : UniformCoupling next C.firstBand ell),
        let W := P.request a'
        let idx := fun q : ℕ => q + N
        let tail := old.reindexCofinal idx (tendsto_add_atTop_nat N)
        2 ≤ W.collarWindowConstant ∧ next.Exact ∧ D.uniform_forward_anchors.certified W next ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        (∀ i, (next.family.test i).workingAnchor = (old.family.test (idx i)).workingAnchor + shift) ∧
        (∀ i, (next.family.test i).workingAnchor ≤ (next.family.test i).path.anchor + shift) ∧
        ClockValuesAtMost coupling.control.far.threshold shift ∧
        ClockValuesAtMost coupling.coupled.bounds.threshold shift ∧
        coupling.coupled.sourcePrecision = 1 ∧ tail.Successor shift next ∧
        ClockValuesAtMost next.family.threshold 0 ∧ SelectedReplyEstimates next ∧
        (∀ i j, (next.family.test i).geometry.epsilon j ≤ cap j) ∧
        P.admits a' next ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) := by
  dsimp only
  let R := P.request a
  let root := firstLeafRootRequest F R ell
  have fit : OrdinaryRoomFits C R root := firstLeafRootRequest_roomFits R ell domains
  obtain ⟨a', shift, shift0, refines, _, _, joins, collar, serve⟩ :=
    P.next a root (firstLeafRootRequest_extension F R ell) rfl fit
  have nextJoins := joins.trans ((firstLeafRootRequest_joins F R ell).trans joinless)
  refine ⟨a', shift, shift0, refines, nextJoins, fun cap capPos old anchored clock0 held => ?_⟩
  obtain ⟨N, next, heldNext, exact, _, successor, _, clock, _, estimates, _, ownClock, _, angles, rooms⟩ :=
    serve cap capPos old held clock0
  have certified := P.certified a' next heldNext
  obtain ⟨coupling, precision, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds (D := D) (ell := ell) refines nextJoins next exact
  have offset i : (next.family.test i).workingAnchor ≤ (next.family.test i).path.anchor + shift := by
    rw [(successor i).2.1, ← (successor i).1.2.2.2.2.1]
    change (old.family.test (i + N)).workingAnchor + shift ≤ (old.family.test (i + N)).path.anchor + shift
    rw [anchored (i + N)]
  have given := estimates
  obtain ⟨_, far, common, ready⟩ := given
  have farClock : ClockValuesAtMost coupling.control.far.threshold shift := by
    rw [sameFar]
    exact (clockValuesAtMost_of_forwardTargets next.forward common ready offset).mono
      (by linarith [(P.request a').backstep_positive])
  refine ⟨N, next, coupling, (le_max_right _ _).trans collar, exact, certified, clock,
    fun i => (successor i).2.1, offset, farClock, ?_, precision, successor, ownClock, estimates,
    fun i j => angles i j (by rw [joinless]; simp), heldNext, rooms⟩
  rw [sameBounds, ← sameFar]
  exact farClock

#print axioms root

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
