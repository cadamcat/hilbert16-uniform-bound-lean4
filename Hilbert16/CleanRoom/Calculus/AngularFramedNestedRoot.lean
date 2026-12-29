import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
/-! # The initial coupled prefix in its prescribed nested rooms

The selected joinless result supplies the root coupling on the original
marked paths. Both its clock and its exact seam come from the selected
root bounds.
Source: 03-separation.tex:91–112,270–294,1211–1224,1335–1354.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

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

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
