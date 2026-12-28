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
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedRoot
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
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
/-! # The initial coupled prefix in its prescribed nested rooms

The selected joinless result supplies the root coupling on the original
marked paths. Both its clock and its exact seam come from the selected
root bounds.
Source: 03-separation.tex:91–112,270–294,1211–1224,1335–1354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 5500000 in
/-- Start the actual word's initial coupling on a later selected
joinless answer with prescribed nested geometry. -/
theorem PreparedWindowWordFrame.exists_nestedRootAtRates (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (ell : Space m) (joinless : R.retainedJoins = ∅)
    (fits : (firstLeafRootRequest F R ell).Refines (P.answers.working answer))
    (noJoins : (P.answers.working answer).retainedJoins = ∅)
    (window : 2 ≤ (P.answers.working answer).collarWindowConstant)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {source join : ℝ} {charge : PacketAtom C → ℝ}
    (precise : P.answers.PreciseAtWithCharges answer angle source join charge) :
    let W := P.answers.working answer
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (S : ControlledHistoryFamily P.datum R) (O : OrdinaryRoom n b),
        WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath P.chart P.near S.family strip box ∧ box ⊆ O.larger) →
        O.larger ⊆ (P.answers.admission answer).ordinary.larger →
        ClockValuesAtMost S.family.threshold 0 →
        (∀ i j, 2 * angle j ≤ (S.family.test i).geometry.epsilon j) →
        (∀ i, (S.family.test i).geometry.sideWeight + 1 ≤ sideFloor) →
        (∀ i, power ≤ (S.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix P.datum C.firstBand ell),
          WindowWorkingPrefixWithCharges P.chart P.near growth O W 0 weight power 1 angle Q ∧
          CofinalRoomAdvance S Q.source N shift ∧
          HasAtomSourceCharge Q.source.bounds.toUniformPacketBounds charge := by
  dsimp only
  obtain ⟨shift, weight, shift0, _, floor, next⟩ :=
    PreparedWindowWordFrame.exists_nestedPrescribedSuccessors P answer word angle angle0 capped
      0 power sideFloor low high precise
  refine ⟨shift, weight, shift0, floor, ?_⟩
  intro S O held tracked inside clock smaller side powers
  obtain ⟨strip, box, strips, contained⟩ := tracked
  have none (j : Fin m) : j ∉ R.retainedJoins := by rw [joinless]; exact Finset.notMem_empty _
  obtain ⟨N, nextS, exact, moved, rooms, _, _, _, ownClock, trackedNext, markedNext, rates,
      numeric, listed, _, _, charges⟩ :=
    next before S held strips (contained.trans inside) (fun _ j _ h => (none j h).elim)
      (fun _ j h => (none j h).elim) (fun i j _ => smaller i j)
      (fun i => (side i).trans floor) powers clock
  obtain ⟨coupling, _, seam, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds_with_seam (D := P.datum) (ell := ell) fits noJoins nextS exact
  have cert := (P.certify _ _).mpr ⟨answer, rfl, markedNext⟩
  have farClock : coupling.control.far.threshold.ClockFree := sameFar.symm ▸ rates.clockFree
  have boundsClock : coupling.coupled.bounds.threshold.ClockFree := by
    rw [sameBounds, ← sameFar]
    exact farClock
  let Q : TerminalWorkingPrefix P.datum C.firstBand ell :=
    ⟨P.answers.working answer, nextS, coupling, window, cert⟩
  refine ⟨N, Q, ?_, CofinalRoomAdvance.of_successor N moved rooms, charges⟩
  exact ⟨rfl, exact, listed, clockValuesAtMost_of_clockFree farClock 0,
    clockValuesAtMost_of_clockFree boundsClock 0, ownClock, markedNext,
    ⟨strip.reindex (fun i => i + N), box, trackedNext, contained⟩,
    fun i j => congrFun (numeric i).2.2 j,
    fun i => (numeric i).2.1.le, fun i => (numeric i).1.ge,
    fun i sign => (seam i sign).ge⟩

set_option maxHeartbeats 5500000 in
/-- The first coupled prefix uses the certified family of the selected
cutoff reply, with the same numerical rooms as that reply. -/
theorem exists_coupledRoot_of_recordedSuccessors
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth) (answer : P.Answer)
    {R : PacketRequest m n k b} (before : R.backstep < (P.admission answer).backstep)
    (ell : Space m) (joinless : R.retainedJoins = ∅)
    (fits : (firstLeafRootRequest F R ell).Refines (P.working answer))
    (noJoins : (P.working answer).retainedJoins = ∅)
    (window : 2 ≤ (P.working answer).collarWindowConstant)
    (angle : Fin m → ℝ) (power sideFloor : ℝ)
    (continuations : ∃ shift weight : ℝ, 0 ≤ shift ∧ sideFloor ≤ weight ∧
      NestedPrescribedCutoffSuccessorsWithRecords V near P D.pathSupply D.uniform_forward_anchors.rateConstant
        answer angle shift weight power 0 0 (fun {R} S => D.uniform_forward_anchors.certified R S)
        (D.uniform_forward_anchors.certified (P.working answer))) :
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (S : ControlledHistoryFamily D R) (O : OrdinaryRoom n b),
        D.uniform_forward_anchors.certified R S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        (∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near S.family strip box ∧ box ⊆ O.larger) →
        O.larger ⊆ (P.admission answer).ordinary.larger →
        ClockValuesAtMost S.family.threshold 0 →
        (∀ i j, 2 * angle j ≤ (S.family.test i).geometry.epsilon j) →
        (∀ i, (S.family.test i).geometry.sideWeight + 1 ≤ sideFloor) →
        (∀ i, power ≤ (S.family.test i).geometry.sidePower) →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D C.firstBand ell),
          WindowWorkingPrefixWithCharges V near growth O (P.working answer) 0 weight power 0 angle Q ∧
          CofinalRoomAdvance S Q.source N shift := by
  obtain ⟨shift, weight, shift0, floor, next⟩ := continuations
  refine ⟨shift, weight, shift0, floor, ?_⟩
  intro S O certified held tracked inside clock smaller side powers
  obtain ⟨strip, box, strips, contained⟩ := tracked
  have none (j : Fin m) : j ∉ R.retainedJoins := by rw [joinless]; exact Finset.notMem_empty _
  obtain ⟨N, nextS, exact, moved, rooms, _, _, _, ownClock, trackedNext, markedNext, rates,
      numeric, listed, _, _, _, cert⟩ :=
    next before S certified held strips (contained.trans inside) (fun _ j _ h => (none j h).elim)
      (fun _ j h => (none j h).elim) (fun i j _ => smaller i j)
      (fun i => (side i).trans floor) powers clock
  obtain ⟨coupling, _, seam, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds_with_seam (D := D) (ell := ell) fits noJoins nextS exact
  have farClock : coupling.control.far.threshold.ClockFree := sameFar.symm ▸ rates.clockFree
  have boundsClock : coupling.coupled.bounds.threshold.ClockFree := by
    rw [sameBounds, ← sameFar]
    exact farClock
  let Q : TerminalWorkingPrefix D C.firstBand ell := ⟨P.working answer, nextS, coupling, window, cert⟩
  exact ⟨N, Q, ⟨rfl, exact, listed, clockValuesAtMost_of_clockFree farClock 0,
    clockValuesAtMost_of_clockFree boundsClock 0, ownClock, markedNext,
    ⟨strip.reindex (fun i => i + N), box, trackedNext, contained⟩,
    fun i j => congrFun (numeric i).2.2 j,
    fun i => (numeric i).2.1.le, fun i => (numeric i).1.ge,
    fun i sign => zero_le_one.trans (seam i sign).ge⟩,
    CofinalRoomAdvance.of_successor N moved rooms⟩

#print axioms PreparedWindowWordFrame.exists_nestedRootAtRates
#print axioms exists_coupledRoot_of_recordedSuccessors

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
