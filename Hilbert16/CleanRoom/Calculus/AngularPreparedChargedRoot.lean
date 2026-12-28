import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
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
theorem exists_preparedWorkingRootWithCharges
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessorsWithCharges D near) (certify : P.CertifiesTracked D near)
    (a : P.Answer) (ell : Space m) (O₁ : OrdinaryRoom n b)
    (side : ℝ) (eps cap : Fin m → ℝ) (epsPos : ∀ j, 0 < eps j) (capPos : ∀ j, 0 < cap j)
    (joinless : (P.working a).retainedJoins = ∅)
    (charge : PacketAtom C → ℝ)
    (prepare : P.PreciseLaterAtWithCharges a (firstLeafRootRequest F (P.working a) ell) eps cap charge) :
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
        (∀ i sign, (coupling.coupled.packet i sign).joinPrecision = 1) ∧ tail.Successor shift next ∧
        ClockValuesAtMost next.family.threshold 0 ∧ SelectedReplyEstimates next ∧
        (∀ i j, (next.family.test i).geometry.epsilon j = min (min (W.maximumJoinEpsilon j) (eps j / 2)) (cap j)) ∧
        (∀ i, (next.family.test i).geometry.sideWeight = weight) ∧ coupling.control.sideWeight = weight ∧
        (∀ i, (next.family.test i).geometry.sidePower =
          p) ∧
        WindowTrackedPath V near next.family (strip.reindex idx) box ∧ WindowTrackedFamily V near growth next.family next.evaluation ∧
        (∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test (idx i)).geometry.room sign j).domain) ∧
        HasAtomSourceCharge next.bounds.toUniformPacketBounds charge := by
  dsimp only
  let R := P.working a
  let root := firstLeafRootRequest F R ell
  have kept : ∀ j ∈ R.retainedJoins, eps j ≤ R.maximumJoinEpsilon j := by
    rw [joinless]
    simp
  obtain ⟨a', shift, weight, _, _, shift0, _, refines, _, _, joins, collar, _, _, serve⟩ :=
    chooseNext a root O₁ side 0 eps cap epsPos capPos kept charge prepare
  have nextJoins := joins.trans ((firstLeafRootRequest_joins F R ell).trans joinless)
  refine ⟨a', shift, weight, shift0, refines, nextJoins, fun old oldAngles oldSide clock0 strip box tracked boxes held p low high powers => ?_⟩
  have oldRange i sign j z (here : z ∈ ((old.family.test i).geometry.room sign j).domain) :
      (old.family.test i).ordinary.value z ∈ root.ordinary.larger := by
    refine ((old.family.test i).full_ordinary_range sign j z here ?_).2
    rw [← (old.family.test i).geometry_backstep, ← (old.family.test i).geometry.common_start sign j]
    exact here.1.le
  obtain ⟨N, next, exact, _, successor, _, clock, _, estimates, _, ownClock, trackedNext, heldNext,
    power, angles, sideWeight, rooms, rates, charges⟩ :=
    serve old strip box oldAngles oldSide tracked boxes held clock0 oldRange p low high powers
  obtain ⟨coupling, _, seam, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds_with_seam (D := D) (ell := ell) refines nextJoins next exact
  have certified : D.uniform_forward_anchors.certified (P.working a') next :=
    (certify (P.working a') next).mpr ⟨a', rfl, heldNext⟩
  have farClock : coupling.control.far.threshold.ClockFree := sameFar.symm ▸ rates.clockFree
  let control : CoupledQuantitativeControl coupling.coupled := { coupling.control with
    sideWeight := weight
    side_weight_bound := fun i => (sideWeight i).le }
  let chosen : UniformCoupling (D := D) next C.firstBand ell := { coupling with control := control }
  refine ⟨N, next, chosen, (le_max_right _ _).trans collar, exact, certified, clock,
    fun i => (successor i).2.1, farClock, ?_, seam, successor, ownClock, estimates,
    (fun i j => by simpa only [joinless, Finset.notMem_empty, if_false] using angles i j),
    sideWeight, rfl, power, trackedNext, heldNext, rooms, charges⟩
  change coupling.coupled.bounds.threshold.ClockFree
  rw [sameBounds, ← sameFar]
  exact farClock

#print axioms exists_preparedWorkingRootWithCharges

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
