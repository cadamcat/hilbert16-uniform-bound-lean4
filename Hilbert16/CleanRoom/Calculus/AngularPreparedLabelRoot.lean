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
import Hilbert16.CleanRoom.Calculus.AngularPreparedLabelChain
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericClass
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeAtRoot
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The initial coupling of the selected coefficient chain

The joined part starts from a joinless admitted reply. The root
coupling has source precision one, and the later coefficients use
their own two selected source estimates.
Source: 03-separation.tex:91–112,1236–1287,1335–1392;
04-calculus.tex:42–77,95–158,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

set_option maxHeartbeats 3500000 in
/-- The selected root answer and its shift are fixed before the input
family. At that shift the root coupling uses the bounds of the actual
reply, whose threshold uses only rate and gap comparisons.
Source: `03-separation.tex:91–112,270–294,1211–1224,1335–1354`. -/
theorem exists_preparedWorkingRootAtRate
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near)
    (a : P.Answer) (ell : Space m) (O₁ : OrdinaryRoom n b)
    (side : ℝ) (eps cap : Fin m → ℝ) (epsPos : ∀ j, 0 < eps j) (capPos : ∀ j, 0 < cap j)
    (joinless : (P.working a).retainedJoins = ∅)
    (prepare : P.PreciseLaterAt a (firstLeafRootRequest F (P.working a) ell) eps cap) :
    let R := P.working a
    ∃ (a' : P.Answer) (shift weight : ℝ), 0 ≤ shift ∧
      (firstLeafRootRequest F R ell).Refines (P.working a') ∧
      (P.working a').retainedJoins = ∅ ∧
      ∀ (old : ControlledHistoryFamily D R), (∀ i j, (old.family.test i).geometry.epsilon j = eps j) →
        (∀ i, (old.family.test i).geometry.sideWeight ≤ side) →
        ClockValuesAtMost old.family.threshold 0 →
      ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
        WindowTrackedPath V near old.family strip box → box ⊆ O₁.larger →
        WindowTrackedFamily V near growth old.family old.evaluation →
      ∀ p : ℝ, 2 < p → p ≤ V.power → (∀ i, p ≤ (old.family.test i).geometry.sidePower) →
      ∃ (N : ℕ) (next : ControlledHistoryFamily D (P.working a'))
        (coupling : UniformCoupling next C.firstBand ell),
        let W := P.working a'
        let idx := fun q : ℕ => q + N
        let tail := old.reindexCofinal idx (tendsto_add_atTop_nat N)
        2 ≤ W.collarWindowConstant ∧ next.Exact ∧ D.uniform_forward_anchors.certified W next ∧
        (∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        (∀ i, (next.family.test i).workingAnchor = (old.family.test (idx i)).workingAnchor + shift) ∧
        coupling.control.far.threshold.ClockFree ∧
        coupling.coupled.bounds.threshold.ClockFree ∧
        coupling.coupled.sourcePrecision = 1 ∧ tail.Successor shift next ∧
        ClockValuesAtMost next.family.threshold 0 ∧ SelectedReplyEstimates next ∧
        (∀ i j, (next.family.test i).geometry.epsilon j = min (min (W.maximumJoinEpsilon j) (eps j / 2)) (cap j)) ∧
        (∀ i, (next.family.test i).geometry.sideWeight = weight) ∧ coupling.control.sideWeight = weight ∧
        (∀ i, (next.family.test i).geometry.sidePower =
          p) ∧
        WindowTrackedPath V near next.family (strip.reindex idx) box ∧ WindowTrackedFamily V near growth next.family next.evaluation ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) := by
  dsimp only
  let R := P.working a
  let root := firstLeafRootRequest F R ell
  have kept : ∀ j ∈ R.retainedJoins, eps j ≤ R.maximumJoinEpsilon j := by
    rw [joinless]
    simp
  obtain ⟨a', shift, weight, _, _, shift0, _, refines, _, _, joins, collar, _, _, serve⟩ :=
    chooseNext a root O₁ side 0 eps cap epsPos capPos kept prepare
  have nextJoins := joins.trans ((firstLeafRootRequest_joins F R ell).trans joinless)
  refine ⟨a', shift, weight, shift0, refines, nextJoins, fun old oldAngles oldSide clock0 strip box tracked boxes held p low high powers => ?_⟩
  have oldRange i sign j z (here : z ∈ ((old.family.test i).geometry.room sign j).domain) :
      (old.family.test i).ordinary.value z ∈ root.ordinary.larger := by
    refine ((old.family.test i).full_ordinary_range sign j z here ?_).2
    rw [← (old.family.test i).geometry_backstep, ← (old.family.test i).geometry.common_start sign j]
    exact here.1.le
  obtain ⟨N, next, exact, _, successor, _, clock, _, estimates, _, ownClock, trackedNext, heldNext,
    power, angles, sideWeight, rooms, rates⟩ :=
    serve old strip box oldAngles oldSide tracked boxes held clock0 oldRange p low high powers
  obtain ⟨coupling, precision, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds (D := D) (ell := ell) refines nextJoins next exact
  have certified : D.uniform_forward_anchors.certified (P.working a') next :=
    (certify (P.working a') next).mpr ⟨a', rfl, heldNext⟩
  have farClock : coupling.control.far.threshold.ClockFree := sameFar.symm ▸ rates.clockFree
  let control : CoupledQuantitativeControl coupling.coupled := { coupling.control with
    sideWeight := weight
    side_weight_bound := fun i => (sideWeight i).le }
  let chosen : UniformCoupling (D := D) next C.firstBand ell := { coupling with control := control }
  refine ⟨N, next, chosen, (le_max_right _ _).trans collar, exact, certified, clock,
    fun i => (successor i).2.1, farClock, ?_, precision, successor, ownClock, estimates,
    (fun i j => by simpa only [joinless, Finset.notMem_empty, if_false] using angles i j),
    sideWeight, rfl, power, trackedNext, heldNext, rooms⟩
  change coupling.coupled.bounds.threshold.ClockFree
  rw [sameBounds, ← sameFar]
  exact farClock

set_option maxHeartbeats 6500000 in
/-- Serve the chosen negative child from the fixed initial answer. -/
theorem exists_preparedWorkingNegativeOnAnswer
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near)
    (regime : PacketRegimeWitness C)
    (a : P.Answer) (joinless : (P.working a).retainedJoins = ∅)
    (positive : C.tree.array.IsPositive)
    (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (side : ℝ) (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (readPower : ℝ) (readPower0 : 2 < readPower) (readPowerLe : readPower ≤ V.power)
    (rootReady : P.PreciseLaterAt a
      (firstLeafRootRequest F (P.working a) (exponentCoordinates m ν))
      (P.working a).maximumJoinEpsilon cap)
    (prepare : ∀ (answer : P.Answer) (j : Fin m), j ≤ p →
      (∀ l ∈ (P.working answer).retainedJoins, l < j) →
      (P.working answer).ordinary.larger ⊆ (P.working a).ordinary.larger →
      ∀ t, t = exponentCoordinates m ν j ∨
        t ∈ earlierChildSet C j (exponentCoordinates m ν) (exponentCoordinates m ν j) →
      ∀ (eps : Fin m → ℝ), (∀ l, 0 < eps l) →
        (∀ l ∈ (P.working answer).retainedJoins, eps l ≤ (P.working answer).maximumJoinEpsilon l) →
      ∀ ε : ℝ, 0 < ε → P.PreciseLaterAt answer
        (childRequestAt C (P.working answer) j (exponentCoordinates m ν) t 1 one_pos)
        eps (fun l => min (cap l) ε)) :
    let R₀ := P.working a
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
  let R₀ := P.working a
  let ell := exponentCoordinates m ν
  obtain ⟨a', shift, weight, _, refines, nextJoins, root⟩ :=
    exists_preparedWorkingRootAtRate P chooseNext certify a ell O side
      R₀.maximumJoinEpsilon cap R₀.maximumJoinEpsilon_positive cap0 joinless rootReady
  let W := P.working a'
  let angles j := min (min (W.maximumJoinEpsilon j) (R₀.maximumJoinEpsilon j / 2)) (cap j)
  let power := readPower
  have room : W.ordinary.larger ⊆ R₀.ordinary.larger := refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  have first : C.firstBand ≤ p := Fin.le_def.mpr (by rw [C.firstBand_zero]; exact Nat.zero_le _)
  have heldStart (l : Fin m) (hold : l ∈ (P.working a').retainedJoins) : l < C.firstBand := by
    rw [nextJoins] at hold
    exact (Finset.notMem_empty l hold).elim
  obtain ⟨L, θ, A, c₀, θ0, c₀0, use⟩ :=
    exists_preparedWorkingNegativeAfterPrefix P chooseNext certify regime
      ν p hp c hc O R₀ (earlier_zeroSubtree_of_firstNegative positive negative) cap cap0 prepare
      C.firstBand first a' shift 0 weight power 1 angles le_rfl
      readPower0 readPowerLe one_pos
      (fun j => lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (R₀.maximumJoinEpsilon_positive j))) (cap0 j))
      (fun j _ => (min_le_left _ _).trans (min_le_left _ _)) room heldStart
  refine ⟨L, θ, A, c₀, θ0, c₀0, fun Seed hSeed => use Seed ?_⟩
  intro S hS seed
  obtain ⟨clock, shape, strip, box, tracked, contains⟩ := hSeed S seed
  obtain ⟨_, _, held⟩ := (certify _ S).mp hS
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

#print axioms exists_preparedWorkingRootAtRate
#print axioms exists_preparedWorkingNegativeOnAnswer

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
