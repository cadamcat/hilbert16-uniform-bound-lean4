import Hilbert16.CleanRoom.Calculus.AngularFramedNestedCoupling
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDonorUpgrade
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
/-! # Advance a selected prefix in its prescribed nested rooms

At the next band the chosen working answer carries the same marked
input, the earlier rooms, its prescribed side and the paid seam.
Source: 03-separation.tex:959–1115,1211–1287;
04-calculus.tex:417–429,504–537.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- The selected word advances one prefix in the precise nested
geometry used later by the negative child reads. -/
theorem exists_nestedCutoffAdvance_of_recordedContinuation
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (answer : P.Answer) (recorded : RecordedCutoffContinuation V near D P answer)
    (tails : TrackedCertificatesOnTails V near D growth)
    {R : PacketRequest m n k b} (before : R.backstep < (P.admission answer).backstep)
    (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ V.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix D p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R seamDemand p ell (ell p) hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell (ell p) requestAngle requestAnglePos).RefinesExceptAngles (P.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.working answer))
    (window : R.collarWindowConstant ≤ (P.working answer).collarWindowConstant)
    (joins : (P.working answer).retainedJoins = insert p R.retainedJoins)
    (precise : P.PreciseAtWithCutoffs answer angle 0 0) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let W := P.working answer
    let clock := workingChildClockBound old 0 0 bound
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (Q : TerminalWorkingPrefix D p ell) (O : OrdinaryRoom n b) (side : ℝ) (oldAngles : Fin m → ℝ),
        WindowWorkingPrefixWithCharges V near growth O R old side power 0 oldAngles Q →
        O.larger ⊆ (P.admission answer).ordinary.larger → parentReady Q →
        (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
        (∀ j ∈ Q.request.retainedJoins, angle j = oldAngles j) →
        (∀ j ∉ Q.request.retainedJoins, 2 * angle j ≤ oldAngles j) →
        side + 1 ≤ sideFloor →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithCharges V near growth O W clock weight power 0 angle Q' ∧
          CofinalRoomAdvance Q.source Q'.source N shift := by
  dsimp only
  obtain ⟨shift, weight, shift0, sided, advance⟩ :=
    exists_coupledCutoffChild_of_recordedSuccessors V near D P answer before p ell (ell p) hp angle power sideFloor
      small lead0 requestAnglePos fresh demand seamFit window joins
      (recorded angle angle0 capped lead power sideFloor low high precise) tails
  refine ⟨shift, weight, shift0, sided, ?_⟩
  intro Q O side oldAngles state fits ready closed heldAngles freshAngles sideMargin
  obtain ⟨strip, box, tracked, within⟩ := state.strips
  obtain ⟨N, next, request, exact, moved, control, packet, _, _, strips, marked,
      numeric, listed, familyClock⟩ :=
    advance Q state.request ready state.exact state.control_clock state.packet_clock state.family_clock
      state.marked tracked (within.trans fits) closed
      (fun i j hj => (heldAngles j hj).trans (state.fixed_angles i j).symm)
      (fun i j hj => (freshAngles j hj).trans_eq (state.fixed_angles i j).symm)
      (fun i => (add_le_add_left (state.side_bound i) 1).trans (sideMargin.trans sided)) state.power_bound
  have nextState : WindowWorkingPrefixWithCharges V near growth O (P.working answer)
      (workingChildClockBound old 0 0 bound) weight power 0 angle next :=
    ⟨request, exact, listed, control, packet, familyClock, marked,
      ⟨strip.reindex (fun i => i + N), box, strips, within⟩,
      fun i j => congrFun (numeric i).2.2 j,
      fun i => (numeric i).2.1.le, fun i => (numeric i).1.ge,
      fun i sign => (next.coupling.coupled.packet i sign).joinPrecision_positive.le⟩
  have move {nu : Space m} (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ nu) (e : nu = ell)
      (state' : WindowWorkingPrefixWithCharges V near growth O (P.working answer)
        (workingChildClockBound old 0 0 bound) weight power 0 angle T)
      (advance' : CofinalRoomAdvance Q.source T.source N shift) :
      ∃ Q' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ ell,
        WindowWorkingPrefixWithCharges V near growth O (P.working answer)
          (workingChildClockBound old 0 0 bound) weight power 0 angle Q' ∧
        CofinalRoomAdvance Q.source Q'.source N shift := by
    subst nu
    exact ⟨T, state', advance'⟩
  obtain ⟨out, inRoom, reached⟩ := move next (Function.update_eq_self _ _) nextState moved
  exact ⟨N, out, inRoom, reached⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
