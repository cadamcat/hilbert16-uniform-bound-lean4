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
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalReplyClock
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorClass
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The root prefix on a selected tracked tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

local notation "H" => (P.trackedHistories service regime within)

set_option maxHeartbeats 3500000 in
/-- The selected root answer and its shift are fixed before the input
family. At that shift the root coupling uses the bounds of the actual
reply, with the working-anchor offset as their clock cap.
Source: `03-separation.tex:91–112,270–294,1211–1224,1335–1354`. -/
theorem exists_tracked_root_on_answer (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (ell : Space m) (O₁ : OrdinaryRoom n b)
    (joinless : (P.answers.working a).retainedJoins = ∅)
    (domains : ∀ U, PacketRequest.NewItemDomain C (P.answers.working a)
      (firstLeafRootRequest F (P.answers.working a) ell) U →
      closure (P.answers.working a).ordinary.larger ⊆ U) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working a
    ∃ (a' : P.answers.Answer) (shift : ℝ), 0 ≤ shift ∧
      (firstLeafRootRequest F R ell).Refines (P.answers.working a') ∧
      (P.answers.working a').retainedJoins = ∅ ∧
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∀ (old : ControlledHistoryFamily D R), (∀ i, (old.family.test i).path.anchor = (old.family.test i).workingAnchor) →
        ClockValuesAtMost old.family.threshold 0 →
      ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        Tracked V near old.family strip box → box ⊆ O₁.larger →
        TrackedFamily V near growth old.family old.evaluation →
      ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (next : ControlledHistoryFamily D (P.answers.working a'))
        (coupling : UniformCoupling next C.firstBand ell),
        let W := P.answers.working a'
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
        (∀ i, (next.family.test i).geometry.sidePower =
          ((2 + (2 + p) / 2) / 2)) ∧
        Tracked V near next.family (strip.reindex idx) box ∧ TrackedFamily V near growth next.family next.evaluation ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working a
  let root := firstLeafRootRequest F R ell
  have fit : OrdinaryRoomFits C (R.withRoom root.ordinary) root := by
    exact firstLeafRootRequest_roomFits R ell domains
  obtain ⟨a', shift, shift0, refines, _, _, joins, collar, serve⟩ :=
    exists_tracked_successor_class (within := within) a root (firstLeafRootRequest_extension F R ell) fit O₁
  have nextJoins := joins.trans ((firstLeafRootRequest_joins F R ell).trans joinless)
  refine ⟨a', shift, shift0, refines, nextJoins, fun cap capPos old anchored clock0 strip box tracked boxes held p low high powers => ?_⟩
  have oldRange i sign j z (here : z ∈ ((old.family.test i).geometry.room sign j).domain) :
      (old.family.test i).ordinary.value z ∈ root.ordinary.larger := by
    refine ((old.family.test i).full_ordinary_range sign j z here ?_).2
    rw [← (old.family.test i).geometry_backstep, ← (old.family.test i).geometry.common_start sign j]
    exact here.1.le
  obtain ⟨N, next, exact, _, successor, _, clock, _, certified, estimates, ownClock, trackedNext, heldNext,
    power, _, angles, rooms⟩ :=
    serve cap capPos old strip box tracked boxes held clock0 oldRange p low high powers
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
      (by linarith [(P.answers.working a').backstep_positive])
  refine ⟨N, next, coupling, (le_max_right _ _).trans collar, exact, certified, clock,
    fun i => (successor i).2.1, offset, farClock, ?_, precision, successor, ownClock, estimates,
    fun i j => angles i j (by rw [joinless]; simp), power, trackedNext, heldNext, rooms⟩
  rw [sameBounds, ← sameFar]
  exact farClock

#print axioms exists_tracked_root_on_answer

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
