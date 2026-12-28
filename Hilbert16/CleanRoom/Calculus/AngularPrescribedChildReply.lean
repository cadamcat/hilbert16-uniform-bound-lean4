import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCouplePreparedOrigins
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowGeometry
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
/-! # The prepared reply at a prescribed fresh contour

For an actual selected answer, read the chosen rays at its angle and
keep the held joins on the old paths. The selected reply takes the common
later working cut and retains its exact numerical source charges.
Source: 03-separation.tex:91–112,142–172,1211–1287,1335–1392;
04-calculus.tex:42–77,95–158,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {R : PacketRequest m n k b}

set_option maxHeartbeats 3700000 in
/-- The selected admission may use prescribed fresh contours. Its later
working family carries the same marked germs at the retained joins. -/
theorem selected_window_successor_on_prescribed_vector
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near) (below : ∀ a, service.Below (P.admission a))
    (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (orders : (P.admission a).taylorOrder ≤ (P.admission a).jetOrder)
    (old : SelectedHistoryFamily (P.windowHistoryStates first paid joins service regime within below).availability 2 R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near old.family O box)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (angles : ∀ i j, j ∈ R.retainedJoins → angle j = (old.family.test i).geometry.epsilon j)
    {history weight power : ℝ} (history0 : 0 ≤ history) (low : 2 < power) (high : power ≤ V.power)
    (serve : WindowRaySamplesAtAngles V near (P.admission a) angle history weight old.family O box)
    {source join : ℝ} {charge : PacketAtom C → ℝ}
    (precise : P.PreciseAtWithCharges a angle source join charge)
    {shift : ℝ} (delayed : history + 2 * (P.admission a).backstep + 3 ≤ shift) :
    let A := P.windowHistoryStates first paid joins service regime within below
    ∃ (N : ℕ) (Z : SelectedHistoryFamily A.availability 2 (P.working a)),
      let idx (i : ℕ) := i + N
      Z.Exact ∧ Z.StartFloor ∧ (old.reindexCofinal idx (tendsto_add_atTop_nat N)).Successor shift Z ∧
      ExpressionsKept old.family Z.family ∧ UniformGoodContourPhase Z.family ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family (O.reindex idx) box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      SelectedRateEstimates Z growth ∧ (∀ i, (Z.history i).answer = a) ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧ (Z.family.test i).geometry.sideWeight = weight ∧
        (Z.family.test i).geometry.epsilon = angle) ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      source ≤ Z.bounds.sourcePrecision ∧ join ≤ Z.bounds.joinPrecision ∧
      HasAtomSourceCharge Z.bounds.toUniformPacketBounds charge := by
  dsimp only
  obtain ⟨N, B, seed, geometry, controls⟩ :=
    selectedWindowGeometry_at_prescribedVector (E := fun i => (old.evaluation i).flag)
      P a word orders T old.forward old.anchors_far held.lifts closedBefore angle angle0 angles
      history0 low.le high serve
  let tail := old.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)
  have tailHeld : WindowTrackedFamily V near growth tail.family tail.evaluation := held.reindex _
  have back : (P.admission a).backstep - R.backstep ≤ shift := by
    linarith [R.backstep_positive, (P.admission a).backstep_positive]
  obtain ⟨Z, exact, floor, successor, expressions, listed, phase, estimates, clock, tracked, keeps, anglesZ, _, grows,
    answer, sourceLow, joinLow, charges⟩ :=
    selected_window_successor_at_contours_with_charges P first paid joins service regime within below a tail tailHeld
      geometry low high delayed back (fun i => (controls i).1) precise
  exact ⟨N, Z, exact, floor, successor, fun e used => expressions e used, phase.1, estimates, clock, tracked, keeps,
    grows, answer, fun i => ⟨(anglesZ i).1, (anglesZ i).2.1.trans (controls i).2,
      (anglesZ i).2.2.trans (controls i).1⟩, listed, sourceLow, joinLow, charges⟩

/-- Use the admission angles as the prescribed contour of the reply. -/
theorem selected_window_successor_on_prescribed_rays
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near) (below : ∀ a, service.Below (P.admission a))
    (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (orders : (P.admission a).taylorOrder ≤ (P.admission a).jetOrder)
    (old : SelectedHistoryFamily (P.windowHistoryStates first paid joins service regime within below).availability 2 R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near old.family O box)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (angles : ∀ i j, j ∈ R.retainedJoins → (P.admission a).maximumJoinEpsilon j = (old.family.test i).geometry.epsilon j)
    {history weight power : ℝ} (history0 : 0 ≤ history) (low : 2 < power) (high : power ≤ V.power)
    (serve : WindowRaySamplesWithSide V near (P.admission a) history weight old.family O box)
    {source join : ℝ} {charge : PacketAtom C → ℝ}
    (precise : P.PreciseAtWithCharges a (P.admission a).maximumJoinEpsilon source join charge)
    {shift : ℝ} (delayed : history + 2 * (P.admission a).backstep + 3 ≤ shift) :
    let A := P.windowHistoryStates first paid joins service regime within below
    ∃ (N : ℕ) (Z : SelectedHistoryFamily A.availability 2 (P.working a)),
      let idx (i : ℕ) := i + N
      Z.Exact ∧ Z.StartFloor ∧ (old.reindexCofinal idx (tendsto_add_atTop_nat N)).Successor shift Z ∧
      ExpressionsKept old.family Z.family ∧ UniformGoodContourPhase Z.family ∧
      SelectedReplyEstimates Z ∧ (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
      WindowTrackedPath V near Z.family (O.reindex idx) box ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
      SelectedRateEstimates Z growth ∧ (∀ i, (Z.history i).answer = a) ∧
      (∀ i, (Z.family.test i).geometry.sidePower = power ∧ (Z.family.test i).geometry.sideWeight = weight ∧
        (Z.family.test i).geometry.epsilon = (P.admission a).maximumJoinEpsilon) ∧
      (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      source ≤ Z.bounds.sourcePrecision ∧ join ≤ Z.bounds.joinPrecision ∧
      HasAtomSourceCharge Z.bounds.toUniformPacketBounds charge :=
  selected_window_successor_on_prescribed_vector P first paid joins service regime within below a word orders
    old held T closedBefore (P.admission a).maximumJoinEpsilon (P.admission a).maximumJoinEpsilon_positive angles
    history0 low high serve precise delayed

#print axioms selected_window_successor_on_prescribed_vector
#print axioms selected_window_successor_on_prescribed_rays

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
