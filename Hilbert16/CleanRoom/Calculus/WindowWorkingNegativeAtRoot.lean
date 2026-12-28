import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixPath
import Hilbert16.CleanRoom.Calculus.WindowWorkingRootRate
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The negative-label estimate from a prepared joinless request

At the original selected request the root coupling has precision one.
Choose the later requests along the prefix before reading any sequence
of certified points at the negative label.
Source: `03-separation.tex:91–112,1211–1264,1335–1392`;
`04-calculus.tex:504–532`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 6500000 in
/-- Serve the chosen negative child from the fixed initial answer. -/
theorem exists_window_working_negative_on_answer_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (joinless : (P.answers.working a).retainedJoins = ∅)
    (positive : C.tree.array.IsPositive)
    (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (side : ℝ) (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (readPower : ℝ) (readPower0 : 2 < readPower) (readPowerLe : readPower ≤ V.power)
    (rootReady : P.answers.PreciseLaterAt a
      (firstLeafRootRequest F (P.answers.working a) (exponentCoordinates m ν))
      (P.answers.working a).maximumJoinEpsilon cap)
    (prepare : ∀ (answer : P.answers.Answer) (j : Fin m), j ≤ p →
      (∀ l ∈ (P.answers.working answer).retainedJoins, l < j) →
      (P.answers.working answer).ordinary.larger ⊆ (P.answers.working a).ordinary.larger →
      ∀ t, t = exponentCoordinates m ν j ∨
        t ∈ earlierChildSet C j (exponentCoordinates m ν) (exponentCoordinates m ν j) →
      ∀ (eps : Fin m → ℝ), (∀ l, 0 < eps l) →
        (∀ l ∈ (P.answers.working answer).retainedJoins, eps l ≤ (P.answers.working answer).maximumJoinEpsilon l) →
      ∀ ε : ℝ, 0 < ε → P.answers.PreciseLaterAt answer
        (childRequestAt C (P.answers.working answer) j (exponentCoordinates m ν) t 1 one_pos)
        eps (fun l => min (cap l) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    let R₀ := P.answers.working a
    ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
      ∀ Seed : ControlledHistoryFamily D R₀ → Prop,
      (∀ S : ControlledHistoryFamily D R₀, Seed S →
        ClockValuesAtMost S.family.threshold 0 ∧
        (∀ i, (S.family.test i).geometry.epsilon = R₀.maximumJoinEpsilon ∧
          (S.family.test i).geometry.sideWeight ≤ side ∧
          V.power ≤ (S.family.test i).geometry.sidePower) ∧
        ∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ O.larger) →
      ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
        Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A readPower c₀) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R₀ := P.answers.working a
  let ell := exponentCoordinates m ν
  obtain ⟨a', shift, weight, _, refines, nextJoins, root⟩ :=
    exists_window_working_root_atWeight_atPower (within := within) later targets probes order coherence a ell O side
      R₀.maximumJoinEpsilon cap R₀.maximumJoinEpsilon_positive cap0 joinless rootReady windowService backgrounds
  let W := P.answers.working a'
  let angles j := min (min (W.maximumJoinEpsilon j) (R₀.maximumJoinEpsilon j / 2)) (cap j)
  let power := readPower
  have room : W.ordinary.larger ⊆ R₀.ordinary.larger := refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  have first : C.firstBand ≤ p := Fin.le_def.mpr (by rw [C.firstBand_zero]; exact Nat.zero_le _)
  have heldStart (l : Fin m) (hold : l ∈ (P.answers.working a').retainedJoins) : l < C.firstBand := by
    rw [nextJoins] at hold
    exact (Finset.notMem_empty l hold).elim
  obtain ⟨L, θ, A, c₀, θ0, c₀0, use⟩ :=
    exists_window_working_negative_after_prefix_atPower (within := within) later targets probes order coherence
      ν p hp c hc O R₀ (earlier_zeroSubtree_of_firstNegative positive negative) cap cap0 prepare
      C.firstBand first a' shift 0 weight power 1 angles le_rfl
      readPower0 readPowerLe one_pos
      (fun j => lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (R₀.maximumJoinEpsilon_positive j))) (cap0 j))
      (fun j _ => (min_le_left _ _).trans (min_le_left _ _)) room heldStart windowService backgrounds
  refine ⟨L, θ, A, c₀, θ0, c₀0, fun Seed hSeed => use Seed ?_⟩
  intro S hS seed
  obtain ⟨clock, shape, strip, box, tracked, contains⟩ := hSeed S seed
  obtain ⟨_, _, held⟩ := hS
  obtain ⟨N, T, coupling, window, exact', cert, listedClock, _, control, packet, rate, same,
    familyClock, _, fixedAngles, fixedWeight, _, fixedPower, laterStrip, laterHeld, rooms⟩ :=
    root S (fun i j => congrFun (shape i).1 j) (fun i => (shape i).2.1)
      clock strip box tracked contains held readPower readPower0 readPowerLe
      (fun i => readPowerLe.trans (shape i).2.2)
  let Q : TerminalWorkingPrefix D C.firstBand ell :=
    ⟨W, T, coupling, window, cert⟩
  have state : WindowWorkingPrefixWithNumbers V near growth O W 0 weight power 1 angles Q :=
    ⟨rfl, exact', listedClock, clockValuesAtMost_of_clockFree control 0,
      clockValuesAtMost_of_clockFree packet 0, familyClock, laterHeld,
      ⟨strip.reindex (fun i => i + N), box, laterStrip, contains⟩,
      fixedAngles, fun i => (fixedWeight i).le, fun i => (fixedPower i).ge, rate.ge⟩
  exact ⟨N, Q, state, CofinalRoomAdvance.of_successor N same rooms⟩

#print axioms exists_window_working_negative_on_answer_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
