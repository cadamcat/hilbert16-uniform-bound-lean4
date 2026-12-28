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
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedCoupling
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedFixedAdvance
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Separation.UniformFamilies
/-! # Advance a selected prefix in its prescribed nested rooms

At the next band the chosen working answer carries the same marked
input, the earlier rooms, its prescribed side and the paid seam.
Source: 03-separation.tex:959–1115,1211–1287;
04-calculus.tex:417–429,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}


set_option maxHeartbeats 6000000 in
/-- The selected word advances one prefix in the precise nested
geometry used later by the negative child reads. -/
theorem PreparedWindowWordFrame.exists_nestedAdvanceAtRates (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix P.datum p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := P.chart) (near := P.near) (growth := growth)
      R seamDemand p ell (ell p) hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell (ell p) requestAngle requestAnglePos).RefinesExceptAngles (P.answers.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.answers.working answer))
    (window : R.collarWindowConstant ≤ (P.answers.working answer).collarWindowConstant)
    (joins : (P.answers.working answer).retainedJoins = insert p R.retainedJoins)
    {parentJoin source join seam : ℝ} (parentJoin0 : 0 < parentJoin) (join0 : 0 < join) (seam0 : 0 < seam)
    (seamFloor : seam ≤ min (min parentJoin join / 4) (isolationRate (ell p) (angle p) δ κ))
    {charge : PacketAtom C → ℝ} (precise : P.answers.PreciseAtWithCharges answer angle source join charge) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let W := P.answers.working answer
    let clock := workingChildClockBound old 0 0 bound
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (Q : TerminalWorkingPrefix P.datum p ell) (O : OrdinaryRoom n b) (side : ℝ) (oldAngles : Fin m → ℝ),
        WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power parentJoin oldAngles Q →
        O.larger ⊆ (P.answers.admission answer).ordinary.larger → parentReady Q →
        (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
        (∀ j ∈ Q.request.retainedJoins, angle j = oldAngles j) →
        (∀ j ∉ Q.request.retainedJoins, 2 * angle j ≤ oldAngles j) →
        side + 1 ≤ sideFloor →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix P.datum nextBand ell),
          WindowWorkingPrefixWithCharges P.chart P.near growth O W clock weight power seam angle Q' ∧
          CofinalRoomAdvance Q.source Q'.source N shift ∧
          HasAtomSourceCharge Q'.source.bounds.toUniformPacketBounds charge ∧
          ∀ i sign q,
            let j := (Q'.coupling.coupled.packet i sign).sourceBand q
            PieceSourceOrigin Q'.source.bounds i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
              ((Q'.coupling.coupled.packet i sign).source q) ∨
            (min (seam / 2) 1) ^ 2 ≤ ((Q'.coupling.coupled.packet i sign).source q).precision *
              ((Q'.coupling.coupled.packet i sign).source q).costLower := by
  dsimp only
  obtain ⟨shift, weight, shift0, sided, advance⟩ :=
    PreparedWindowWordFrame.exists_coupledChild_atNestedVector (old := old) P answer word before
      p ell (ell p) hp angle angle0 capped power sideFloor low high small lead0 requestAnglePos
      fresh demand seamFit window joins parentJoin0 join0 precise
  refine ⟨shift, weight, shift0, sided, ?_⟩
  intro Q O side oldAngles state fits ready closed heldAngles freshAngles sideMargin
  obtain ⟨strip, box, tracked, within⟩ := state.strips
  obtain ⟨N, next, request, exact, moved, control, packet, _, joined, origins, strips, marked,
      numeric, listed, familyClock, charges⟩ :=
    advance Q state.request ready state.exact state.join_bound state.control_clock state.packet_clock state.family_clock
      state.marked tracked (within.trans fits) closed
      (fun i j hj => (heldAngles j hj).trans (state.fixed_angles i j).symm)
      (fun i j hj => (freshAngles j hj).trans_eq (state.fixed_angles i j).symm)
      (fun i => (add_le_add_left (state.side_bound i) 1).trans (sideMargin.trans sided)) state.power_bound
  have costFloor : (min (seam / 2) 1) ^ 2 ≤
      (min (min (min parentJoin join / 4) (isolationRate (ell p) (angle p) δ κ) / 2) 1) ^ 2 :=
    pow_le_pow_left₀ (le_min (by positivity) zero_le_one)
      (min_le_min (div_le_div_of_nonneg_right seamFloor (by norm_num)) le_rfl) _
  let eq : Function.update ell p (ell p) = ell := Function.update_eq_self _ _
  let out : TerminalWorkingPrefix P.datum ⟨p.val + 1, hp⟩ ell := eq ▸ next
  have readyNext : WindowWorkingPrefixWithCharges P.chart P.near growth O (P.answers.working answer)
      (workingChildClockBound old 0 0 bound) weight power seam angle next :=
    ⟨request, exact, listed, control, packet, familyClock, marked,
      ⟨strip.reindex (fun i => i + N), box, strips, within⟩,
      fun i j => congrFun (numeric i).2.2 j,
      fun i => (numeric i).2.1.le, fun i => (numeric i).1.ge,
      fun i sign => seamFloor.trans (joined i sign)⟩
  have output :
      WindowWorkingPrefixWithCharges P.chart P.near growth O (P.answers.working answer)
          (workingChildClockBound old 0 0 bound) weight power seam angle out ∧
        CofinalRoomAdvance Q.source out.source N shift ∧
        HasAtomSourceCharge out.source.bounds.toUniformPacketBounds charge ∧
        ∀ i sign q,
          let j := (out.coupling.coupled.packet i sign).sourceBand q
          PieceSourceOrigin out.source.bounds i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
            ((out.coupling.coupled.packet i sign).source q) ∨
          (min (seam / 2) 1) ^ 2 ≤ ((out.coupling.coupled.packet i sign).source q).precision *
            ((out.coupling.coupled.packet i sign).source q).costLower := by
    have general (ell' : Space m) (next' : TerminalWorkingPrefix P.datum ⟨p.val + 1, hp⟩ ell')
        (equal : ell' = ell)
        (ready' : WindowWorkingPrefixWithCharges P.chart P.near growth O (P.answers.working answer)
          (workingChildClockBound old 0 0 bound) weight power seam angle next')
        (moved' : CofinalRoomAdvance Q.source next'.source N shift)
        (charged' : HasAtomSourceCharge next'.source.bounds.toUniformPacketBounds charge)
        (terms : ∀ i sign q,
          let j := (next'.coupling.coupled.packet i sign).sourceBand q
          PieceSourceOrigin next'.source.bounds i sign j ⟨j.castSucc, prefixCoefficients ell' j⟩
            ((next'.coupling.coupled.packet i sign).source q) ∨
          (min (seam / 2) 1) ^ 2 ≤ ((next'.coupling.coupled.packet i sign).source q).precision *
            ((next'.coupling.coupled.packet i sign).source q).costLower) :
        let lifted : TerminalWorkingPrefix P.datum ⟨p.val + 1, hp⟩ ell := equal ▸ next'
        WindowWorkingPrefixWithCharges P.chart P.near growth O (P.answers.working answer)
            (workingChildClockBound old 0 0 bound) weight power seam angle lifted ∧
          CofinalRoomAdvance Q.source lifted.source N shift ∧
          HasAtomSourceCharge lifted.source.bounds.toUniformPacketBounds charge ∧
          ∀ i sign q,
            let j := (lifted.coupling.coupled.packet i sign).sourceBand q
            PieceSourceOrigin lifted.source.bounds i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
              ((lifted.coupling.coupled.packet i sign).source q) ∨
            (min (seam / 2) 1) ^ 2 ≤ ((lifted.coupling.coupled.packet i sign).source q).precision *
              ((lifted.coupling.coupled.packet i sign).source q).costLower := by
      subst ell'
      exact ⟨ready', moved', charged', terms⟩
    exact general _ next eq readyNext moved charges (fun i sign q => (origins i sign q).imp id (costFloor.trans ·))
  exact ⟨N, out, output⟩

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

set_option maxHeartbeats 6000000 in
/-- The selected word advances one prefix in the precise nested
geometry used later by the negative child reads. -/
theorem PreparedWindowWordFrame.exists_nestedAdvanceAtCutoffs (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix P.datum p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := P.chart) (near := P.near) (growth := growth)
      R seamDemand p ell (ell p) hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell (ell p) requestAngle requestAnglePos).RefinesExceptAngles (P.answers.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.answers.working answer))
    (window : R.collarWindowConstant ≤ (P.answers.working answer).collarWindowConstant)
    (joins : (P.answers.working answer).retainedJoins = insert p R.retainedJoins)
    (precise : P.answers.PreciseAtWithCutoffs answer angle 0 0) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let W := P.answers.working answer
    let clock := workingChildClockBound old 0 0 bound
    ∃ (shift weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (Q : TerminalWorkingPrefix P.datum p ell) (O : OrdinaryRoom n b) (side : ℝ) (oldAngles : Fin m → ℝ),
        WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 oldAngles Q →
        O.larger ⊆ (P.answers.admission answer).ordinary.larger → parentReady Q →
        (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
        (∀ j ∈ Q.request.retainedJoins, angle j = oldAngles j) →
        (∀ j ∉ Q.request.retainedJoins, 2 * angle j ≤ oldAngles j) →
        side + 1 ≤ sideFloor →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix P.datum nextBand ell),
          WindowWorkingPrefixWithCharges P.chart P.near growth O W clock weight power 0 angle Q' ∧
          CofinalRoomAdvance Q.source Q'.source N shift := by
  exact exists_nestedCutoffAdvance_of_recordedContinuation P.chart P.near P.datum P.answers answer
    (PreparedWindowWordFrame.recordedCutoffContinuation P answer word) (PreparedWindowWordFrame.trackedCertificatesOnTails P) before p ell hp angle angle0 capped
    power sideFloor low high small lead0 requestAnglePos fresh demand seamFit window joins precise

#print axioms exists_nestedCutoffAdvance_of_recordedContinuation
#print axioms PreparedWindowWordFrame.exists_nestedAdvanceAtCutoffs
#print axioms PreparedWindowWordFrame.exists_nestedAdvanceAtRates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
