import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingOnReply
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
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
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # The terminal read at a selected answer

The numerical length of the last comparison is chosen with the answer.
A tracked family then takes a tail on which the later answer serves, and
the capped comparison takes a further tail on the same marked paths.
Source: `03-separation.tex:91–112,142–172,1118–1147,1335–1427`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {D : PacketData C} {ell : Space m}

theorem TerminalReadsOn.of_tail {S : ControlledHistoryFamily D R} {anchor : ℕ → ℝ}
    {cap : Fin m → ℝ} {L : ℝ} {N : ℕ}
    (tail : TerminalReadsOn (S.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N))
      ell (fun q => anchor (q + N)) cap L) :
    TerminalReadsOn S ell anchor cap L := by
  obtain ⟨J, T, anchors, paths, lifts, window, rooms, angles, backstep, labels⟩ := tail
  refine ⟨J + N, T, ?_, ?_, ?_, window, ?_, angles, backstep, labels⟩
  · intro q
    rw [← Nat.add_assoc]
    exact anchors q
  · intro q
    rw [← Nat.add_assoc]
    exact paths q
  · intro q
    rw [← Nat.add_assoc]
    exact lifts q
  · intro q sign j
    rw [← Nat.add_assoc]
    exact rooms q sign j

namespace JointGrowth.OwnAnswers

open Hilbert16.FramePolynomial

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

local notation "H" => (P.trackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- For the fixed last-band answer, one distance serves all the tracked
prefixes with the given bounds on their existing clock and anchor offset. -/
theorem exists_tracked_terminal_on_answer (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (ell : Space m) (O₁ : OrdinaryRoom n b)
    (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (room : (P.answers.working a).ordinary.larger ⊆ K)
    (terminal : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K)
    (extension : let R := P.answers.working a
      LaterRequestExtension R (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) R.ordinary))
    (fit : let R := P.answers.working a
      OrdinaryRoomFits C (R.withRoom R.ordinary)
        (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) R.ordinary))
    (offset old : ℝ) (offsetNonneg : 0 ≤ offset) :
    let D := (H).datum regime later targets probes order coherence
    ∃ L : ℝ, 0 ≤ L ∧ ∀ lastPrefix : UniformPrefixFamily D (packetLastBand C) ell,
      lastPrefix.request = P.answers.working a → lastPrefix.source.Exact →
      (∀ c, c ∈ earlierChildSet C (packetLastBand C) ell (ell (packetLastBand C)) → ∀ sign,
        (C.tree.array sign).coeff
          (exponentOfCoordinates m (Function.update ell (packetLastBand C) c)) = 0) →
      (∀ i, (lastPrefix.source.family.test i).workingAnchor ≤ (lastPrefix.source.family.test i).path.anchor + offset) →
      ClockValuesAtMost lastPrefix.coupling.control.far.threshold old →
      ClockValuesAtMost lastPrefix.source.family.threshold 0 →
      ∀ strip : StripTests n b ℕ, ∀ box : Set (ComplexSpace n),
        Tracked V near lastPrefix.source.family strip box → box ⊆ O₁.larger →
        TrackedFamily V near growth lastPrefix.source.family lastPrefix.source.evaluation →
      ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (lastPrefix.source.family.test i).geometry.sidePower) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
        (∀ j, j < packetLastBand C → (lastPrefix.source.family.test 0).geometry.epsilon j ≤ cap j) →
      ∀ anchor : ℕ → ℝ,
      (∀ᶠ i in atTop, (lastPrefix.source.family.test i).workingAnchor + L ≤ anchor i) →
      TerminalReadsOn lastPrefix.source ell anchor cap L := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let last := packetLastBand C
  let R := P.answers.working a
  let Q := terminalRequestAt C R last ell (ell last) R.ordinary
  obtain ⟨a', shift, shift0, refines, compatible, _, joins, _, serve⟩ :=
    exists_tracked_successor_class (within := within) a Q extension fit O₁
  let W := P.answers.working a'
  let margin := terminalReplySourceMargin W.backstep W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant old offset shift last.val
  let L : ℝ := max 3 (max (margin + shift) (1 + max 0 old + 4))
  refine ⟨L, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro lastPrefix req exact zero atAnchor oldClock familyClock strip box tracked compactBox held p low high powers
    cap capPos earlierAngles anchor past
  rcases lastPrefix with ⟨Rold, family, coupled, window, clock, boundedAnchor, certified⟩
  dsimp only at req
  subst Rold
  let lastPrefix : UniformPrefixFamily D last ell := ⟨R, family, coupled, window, clock, boundedAnchor, certified⟩
  have lastFresh : last ∉ R.retainedJoins := by
    intro used
    have readState : (D.pathSupply.state (lastPrefix.member 0).history).request = R := by
      rw [lastPrefix.coupling.history 0, lastPrefix.source.request 0]
    rw [← readState] at used
    exact (lt_irrefl last) ((lastPrefix.member 0).no_later_joins last used)
  have oldRange i sign j z (here : z ∈ ((family.family.test i).geometry.room sign j).domain) :
      (family.family.test i).ordinary.value z ∈ Q.ordinary.larger := by
    refine ((family.family.test i).full_ordinary_range sign j z here ?_).2
    rw [← (family.family.test i).geometry_backstep, ← (family.family.test i).geometry.common_start sign j]
    exact here.1.le
  obtain ⟨N, next, nextExact, floor, successor, expressions, nextClock, phase, nextCert, receipts, nextFamilyClock,
    _, _, _, angles, freshAngles, inside⟩ :=
    serve cap capPos family strip box tracked compactBox held familyClock oldRange p low high powers
  let index := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal index cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail := ⟨a, rfl, held.reindex index⟩
  obtain ⟨tailPrefix, tailReq, tailSource, tailClock, _⟩ :=
    exists_uniform_prefix_on_cofinal lastPrefix exact index cofinal tailCert
  rcases tailPrefix with ⟨Rtail, tailFamily, tailCoupled, tailWindow, tailClockListed, tailOffset, tailKept⟩
  dsimp only at tailReq
  subst Rtail
  dsimp only at tailSource
  have sameTail : tailFamily = tail := eq_of_heq tailSource
  subst tailFamily
  let QP : UniformPrefixFamily D last ell :=
    ⟨R, tail, tailCoupled, tailWindow, tailClockListed, tailOffset, tailKept⟩
  have hzero : ∀ q, EarlierTerminalZero (QP.member q) (ell last) := fun _ => zero
  have hclock : ClockValuesAtMost QP.coupling.control.far.threshold old := by
    change ClockValuesAtMost tailCoupled.control.far.threshold old
    change tailCoupled.control.far.threshold = coupled.control.far.threshold at tailClock
    exact tailClock.symm ▸ oldClock
  have hangle j : next.controls.epsilon j ≤ R.maximumJoinEpsilon j := by
    rw [← next.controls.epsilon_fixed 0 j]
    exact (angles 0 j).trans ((family.family.test (index 0)).join_epsilon_guard j)
  have hlastCap : next.controls.epsilon last ≤ cap last := by
    rw [← next.controls.epsilon_fixed 0 last]
    exact freshAngles 0 last lastFresh
  obtain ⟨losses, far, common, ready⟩ := receipts
  obtain ⟨step, actualShift, sources⟩ := exists_capped_terminal_sources_on_reply D QP hzero K compact room
    terminal next hangle hlastCap refines compatible joins shift0 successor inside nextExact floor expressions
    nextClock phase nextCert offsetNonneg (fun q => atAnchor (index q)) hclock nextFamilyClock losses common ready
  have roomOfCoefficient sign : K ⊆ (C.coefficient sign (Function.update ell last (ell last))).domain := by
    have less : ell last < childBudget (ell last) := by
      unfold childBudget
      linarith [le_max_left (ell last) 0]
    exact terminal.1 sign (ell last) (Or.inl rfl) (by linarith [le_max_right 0 (childBudget (ell last))])
  have pastTail : ∀ᶠ q in atTop, (QP.source.family.test q).workingAnchor +
      max (margin + step.shift) (1 + max 0 old + 4) ≤ anchor (index q) := by
    filter_upwards [cofinal.eventually past] with q late
    rw [actualShift]
    change (family.family.test (q + N)).workingAnchor +
      max (margin + shift) (1 + max 0 old + 4) ≤ anchor (q + N)
    have h := le_max_right (3 : ℝ) (max (margin + shift) (1 + max 0 old + 4))
    change _ + L ≤ _ at late
    dsimp only [L] at late
    linarith
  have oldEpsilon j (below : j < last) : (QP.source.family.test 0).geometry.epsilon j ≤ cap j := by
    change (family.family.test (index 0)).geometry.epsilon j ≤ cap j
    rw [family.controls.epsilon_fixed (index 0) j, ← family.controls.epsilon_fixed 0 j]
    exact earlierAngles j below
  have readyTerminal := cappedTerminalFamilyOn_of_sources QP hzero K compact room roomOfCoefficient
    step hclock sources (fun q => anchor (index q)) pastTail
  exact TerminalReadsOn.of_tail (terminalReadsOn_of_selected_family QP hzero K _ cap (le_max_left _ _) oldEpsilon readyTerminal)

#print axioms exists_tracked_terminal_on_answer

end JointGrowth.OwnAnswers

end Hilbert16.CleanRoom
