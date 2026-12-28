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
import Hilbert16.CleanRoom.Calculus.TerminalChildSelected
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex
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
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.Pending.UniformChildFacts
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The next tracked prefix at the selected child answer

The next finite request fixes the answer and advance. The actual next
collar is chosen with the earlier-child upgrade estimates, while the
request and the advance remain the same.
Source: `03-separation.tex:91–112,142–172,1065–1116,1211–1287,1335–1392`. -/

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

local notation "H" => (P.trackedHistories service regime within)

set_option maxHeartbeats 5500000 in
/-- The selected next answer provides one shift for all inputs. Its
common clock cap uses the preceding offset, clock and earlier upgrades'
clock bounds. The reply retains the same ordinary strips and marks. -/
theorem exists_tracked_child_on_answer (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (extension : let R := P.answers.working answer
      LaterRequestExtension R (childRequestAt C R p ell a requestAngle requestAnglePos))
    (fit : let R := P.answers.working answer
      OrdinaryRoomFits C R (childRequestAt C R p ell a requestAngle requestAnglePos))
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (offset old earlier : ℝ) (offsetNonneg : 0 ≤ offset) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    ∃ (answer' : P.answers.Answer) (shift : ℝ), 0 ≤ shift ∧
      (childRequestAt C R p ell a requestAngle requestAnglePos).Refines (P.answers.working answer') ∧
      (P.answers.working answer').retainedJoins = insert p R.retainedJoins ∧
      ∀ P₀ : UniformPrefixFamily D p ell, P₀.request = R → P₀.source.Exact →
      (∀ i, (P₀.source.family.test i).workingAnchor ≤ (P₀.source.family.test i).path.anchor + offset) →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ U : UniformEarlierUpgrades P₀ a,
      (∀ c (hc : c ∈ earlierChildSet C p ell a), clockValue (U c hc).far ≤ earlier) →
      ∀ ε κ : ℝ, 0 < ε → 0 < κ →
      (∀ c (hc : c ∈ earlierChildSet C p ell a),
        2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision) →
      (∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) →
      ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        Tracked V near P₀.source.family strip box → box ⊆ O₁.larger →
        TrackedFamily V near growth P₀.source.family P₀.source.evaluation →
      ∀ power : ℝ, 2 < power → power ≤ V.power →
        (∀ i, power ≤ (P₀.source.family.test i).geometry.sidePower) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∃ (N : ℕ) (S' : ControlledHistoryFamily D (P.answers.working answer'))
        (Q : UniformCoupling S' ⟨p.val + 1, hp⟩ (Function.update ell p a)),
        let W := P.answers.working answer'
        let idx := fun q : ℕ => q + N
        let v := selectedChildClockBound old offset shift W.backstep earlier
        2 ≤ W.collarWindowConstant ∧ S'.Exact ∧ D.uniform_forward_anchors.certified W S' ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        (∀ i, SamePacketPath (P₀.source.family.test (idx i)) (S'.family.test i) ∧
          (S'.family.test i).workingAnchor = (P₀.source.family.test (idx i)).workingAnchor + shift ∧
          (S'.evaluation i).lift = (P₀.source.evaluation (idx i)).lift) ∧
        (∀ i, (S'.family.test i).workingAnchor ≤ (S'.family.test i).path.anchor + (offset + shift)) ∧
        ClockValuesAtMost Q.control.far.threshold v ∧ ClockValuesAtMost Q.coupled.bounds.threshold v ∧
        (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold v ∧ (Q.control.inner_proxies hp).offset = 0) ∧
        (∀ i j, (S'.family.test i).geometry.epsilon j ≤ (P₀.source.family.test (idx i)).geometry.epsilon j) ∧
        (∀ i, (S'.family.test i).geometry.epsilon p ≤ cap p) ∧
        (∀ i, (S'.family.test i).geometry.sidePower =
          ((2 + (2 + power) / 2) / 2)) ∧
        ClockValuesAtMost S'.family.threshold 0 ∧ SelectedReplyEstimates S' ∧
        Tracked V near S'.family (strip.reindex idx) box ∧ TrackedFamily V near growth S'.family S'.evaluation ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((P₀.source.family.test (idx i)).geometry.room sign j).domain) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working answer
  let childReq := childRequestAt C R p ell a requestAngle requestAnglePos
  have fits : OrdinaryRoomFits C (R.withRoom childReq.ordinary) childReq := fit
  obtain ⟨answer', shift, shift0, refines, compatible, _, joins, _, serve⟩ :=
    exists_tracked_successor_class (within := within) answer childReq extension fits O₁
  refine ⟨answer', shift, shift0, refines, joins, ?_⟩
  intro P₀ req oldExact anchor clock₀ bounds₀ familyClock U clocks ε κ epsPos kPos small smallκ strip box
    tracked boxFit held power powerLow powerHigh powers cap capPos
  rcases P₀ with ⟨Rold, family, coupled, window, clock, boundedAnchor, certified⟩
  dsimp only at req
  subst Rold
  let P₀ : UniformPrefixFamily D p ell := ⟨R, family, coupled, window, clock, boundedAnchor, certified⟩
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
  let extra j := min (cap j) ε
  obtain ⟨N, next, exact, _, successor, expressions, nextClock, phase, nextCert, receipts, nextFamilyClock,
    nextStrip, nextHeld, sidePower, angles, freshAngles, inside⟩ :=
    serve extra (fun j => lt_min (capPos j) epsPos) family strip box tracked boxFit held familyClock oldRange
      power powerLow powerHigh powers
  let idx := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal idx cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail := ⟨answer, rfl, held.reindex idx⟩
  obtain ⟨Ptail, reqTail, tailSource, tailClock, tailBounds⟩ :=
    exists_uniform_prefix_on_cofinal P₀ oldExact idx cofinal tailCert
  rcases Ptail with ⟨Rtail, tailFamily, tailCoupled, tailWindow, tailClockListed, tailOffset, tailKept⟩
  dsimp only at reqTail
  subst Rtail
  dsimp only at tailSource
  have sameTail : tailFamily = tail := eq_of_heq tailSource
  subst tailFamily
  let QP : UniformPrefixFamily D p ell :=
    ⟨R, tail, tailCoupled, tailWindow, tailClockListed, tailOffset, tailKept⟩
  have onHistory q : (P₀.member (idx q)).history = (QP.member q).history := by
    rw [P₀.coupling.history (idx q), QP.coupling.history q]
    rfl
  have tailClock' : QP.coupling.control.far.threshold = P₀.coupling.control.far.threshold := tailClock
  have tailBounds' : QP.coupling.coupled.bounds.threshold = P₀.coupling.coupled.bounds.threshold := tailBounds
  have earlierOnTail (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) :=
    Hilbert16.CleanRoom.UniformChildUpgrade.exists_on_cofinal (A := P₀) (B := QP) (U c hc) idx
      (fun _ => rfl) (fun _ mem => mem)
    onHistory tailBounds'
  choose earlierU prec angle far using earlierOnTail
  have chosenEps : next.controls.epsilon p ≤ ε := by
    rw [← next.controls.epsilon_fixed 0 p]
    exact (freshAngles 0 p fresh).trans (min_le_right _ _)
  have earlierSmall c hc : 2 * ε ≤ (earlierU c hc).epsilon ∧ 4 * (a - c) * ε ≤ (earlierU c hc).precision := by
    rw [angle c hc, prec c hc]
    exact small c hc
  have clockTail : ClockValuesAtMost QP.coupling.control.far.threshold old := tailClock'.symm ▸ clock₀
  have boundsTail : ClockValuesAtMost QP.coupling.coupled.bounds.threshold old := tailBounds'.symm ▸ bounds₀
  have nextOffset i : (next.family.test i).workingAnchor ≤ (next.family.test i).path.anchor + (offset + shift) := by
    rw [(successor i).2.1, ← (successor i).1.2.2.2.2.1]
    have h := anchor (idx i)
    change (family.family.test (idx i)).workingAnchor + shift ≤ (family.family.test (idx i)).path.anchor + (offset + shift)
    linarith
  obtain ⟨coupling, _, _, _, _, childClock, childBounds, proxies⟩ :=
    exists_uniform_child_prefix_on_reply D QP a hp earlierU ε epsPos earlierSmall next requestAnglePos
      refines compatible joins chosenEps exact nextClock nextCert shift0 successor expressions phase offsetNonneg
      (fun q => anchor (idx q)) clockTail boundsTail nextFamilyClock
      (fun c hc => by rw [far c hc]; exact clocks c hc) receipts δ hδ hδtree κ kPos
      (fun c hc => by rw [prec c hc]; exact smallκ c hc)
  obtain ⟨_, _, _, _, _, _, window', _, _, _⟩ :=
    uniform_child_request_facts QP a requestAngle requestAnglePos hp next refines compatible joins
  exact ⟨N, next, coupling, window', exact, nextCert, nextClock,
    fun i => ⟨(successor i).1, (successor i).2.1, (successor i).2.2.1⟩,
    nextOffset, childClock, childBounds, proxies, angles, fun i => (freshAngles i p fresh).trans (min_le_left _ _),
    sidePower, nextFamilyClock, receipts, nextStrip, nextHeld, inside⟩

#print axioms exists_tracked_child_on_answer

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
