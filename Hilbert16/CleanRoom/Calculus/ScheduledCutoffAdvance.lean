import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDonorUpgrade
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The next prefix and the earlier-child donor on a retained contour

The finite choices precede the numerical contours. Each estimate
uses the recorded scalar answer at the chosen occurrence and the
certified histories of the same calculation.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- The selected word advances one prefix in the precise nested
geometry used later by the negative child reads. -/
theorem exists_nestedCutoffAdvance_of_scheduledContinuation
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (answer : P.Answer) (recorded : ScheduledCutoffContinuation V near D P answer)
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
    exists_coupledCutoffChild_of_scheduledSuccessors V near D P answer before p ell (ell p) hp angle power sideFloor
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

set_option maxHeartbeats 6500000 in
/-- The selected cutoff reply gives the measured donor at the entering seam. -/
theorem exists_nestedCutoffDonor_of_scheduledContinuation
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (answer : P.Answer) (recorded : ScheduledCutoffContinuation V near D P answer)
    (tails : TrackedCertificatesOnTails V near D growth)
    (regime : PacketRegimeWitness C)
    {R : PacketRequest m n k b} (before : R.backstep < (P.admission answer).backstep)
    (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ V.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead) (old0 : 0 ≤ old)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix D p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R seamDemand p ell c hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell c requestAngle requestAnglePos).RefinesExceptAngles (P.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.working answer))
    (window : R.collarWindowConstant ≤ (P.working answer).collarWindowConstant)
    (joins : (P.working answer).retainedJoins = insert p R.retainedJoins)
    (precise : P.PreciseAtWithCutoffs answer angle 0 0)
    (e σ sumAngles acoef : ℝ) (e0 : 0 < e) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (acoef0 : 0 < acoef)
    (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (angles : ∀ j ≤ p, e ≤ angle j) (angleSum : (∑ j, angle j) ≤ sumAngles)
    (seam : σ ≤ (min (isolationRate c (angle p) δ κ / 2) 1) ^ 2) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let rate := weightedUpgradeRate m σ e (3 * (Real.exp 1 + 1)) 6 acoef
      (∑ h, ∑ l, |F.coefficient h l|) sumAngles
    ∃ (shift clock weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (Q : TerminalWorkingPrefix D p ell) (O : OrdinaryRoom n b) (side : ℝ) (oldAngles : Fin m → ℝ),
        WindowWorkingPrefixWithCharges V near growth O R old side power 0 oldAngles Q →
        O.larger ⊆ (P.admission answer).ordinary.larger → parentReady Q →
        (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
        (∀ j ∈ Q.request.retainedJoins, angle j = oldAngles j) →
        (∀ j ∉ Q.request.retainedJoins, 2 * angle j ≤ oldAngles j) →
        side + 1 ≤ sideFloor →
        ∃ (N M : ℕ) (Q' : TerminalWorkingPrefix D p ell)
          (donor T : TerminalWorkingPrefix D nextBand (Function.update ell p c))
          (U : WorkingChildUpgrade Q' c),
          WorkingPrefixTail Q Q' (M + N) ∧ WorkingPrefixTail donor T M ∧
          WindowWorkingPrefixWithCharges V near growth O R old side power 0 oldAngles Q' ∧
          rate ≤ U.precision ∧ e ≤ U.epsilon ∧ max (clockValue U.far) U.lead ≤ clock ∧
          CofinalRoomAdvance Q.source donor.source N shift ∧
          ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧ p < (U.upgrade i).contourLevel ∧
            (U.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (U.upgrade i).selected.geometry.sidePower := by
  dsimp only
  obtain ⟨shift, weight, shift0, sided, child⟩ :=
    exists_coupledCutoffChild_of_scheduledSuccessors V near D P answer before p ell c hp angle power sideFloor
      small lead0 requestAnglePos fresh demand seamFit window joins
      (recorded angle angle0 capped lead power sideFloor low high precise) tails
  let W := P.working answer
  let v := workingChildClockBound old 0 0 bound
  let clockBound := max 0 (max old (selectedUpgradeClock v W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant (p.val + 1) + 4))
  let leadBound := shift + selectedUpgradeMargin v W.backstep W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant (p.val + 1) + 4
  have v0 : 0 ≤ v := old0.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨shift, max clockBound leadBound, weight, shift0, sided, ?_⟩
  intro Q O side oldAngles state fits ready closed heldAngles freshAngles sideMargin
  obtain ⟨strip, box, tracked, within⟩ := state.strips
  obtain ⟨N, donor, req, exact, moved, control, packet, inner, entering, strips, held, numeric, _, _⟩ :=
    child Q state.request ready state.exact state.control_clock state.packet_clock state.family_clock
      state.marked tracked (within.trans fits) closed
      (fun i j hj => (heldAngles j hj).trans (state.fixed_angles i j).symm)
      (fun i j hj => (freshAngles j hj).trans_eq (state.fixed_angles i j).symm)
      (fun i => (add_le_add_left (state.side_bound i) 1).trans (sideMargin.trans sided)) state.power_bound
  have parentCert (n : ℕ) : D.uniform_forward_anchors.certified Q.request
      (Q.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    tails Q.source Q.certified state.marked n
  have donorCert (n : ℕ) : D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    tails donor.source donor.certified held n
  have freeRules i : FollowsFreeRules (donor.source.family.test i).path := (strips.explicit i).tuned.follows
  have donorAngles i j (hj : j ≤ p) : e ≤ (donor.source.family.test i).geometry.epsilon j :=
    (angles j hj).trans_eq (congrFun (numeric i).2.2.symm j)
  have paid : PrecedingJoinSourceFloor donor.coupling.coupled σ :=
    fun i sign hp q z active index => seam.trans (entering i sign hp q z active index)
  have capSum : ∑ j, donor.coupling.control.epsilon j ≤ sumAngles := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) angleSum
    rw [← donor.coupling.control.epsilon_fixed 0 j]
    exact (congrFun (numeric 0).2.2 j).le
  have zero' : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero zero
  obtain ⟨M, Q', upgrade, T, tail, _, joinRate, clockU, leadU, angleU, decay, donorTail, read⟩ :=
    earlierUpgrade_on_workingCut_withJoinRates Q c hp donor
      moved.path moved.lift state.exact exact parentCert donorCert regime
      freeRules zero zero' v0 shift0 moved.anchor state.listed
      state.control_clock control packet (fun j => (inner j).1) (fun j => (inner j).2)
      e0 donorAngles acoef0 coeff σ0 σ1 paid capSum
  refine ⟨N, M, Q', donor, T, upgrade, tail, donorTail, state.on_tail tail joinRate,
    decay, angleU, ?_, moved, fun i => ?_⟩
  · have clockPaid : clockValue upgrade.far ≤ clockBound := by simpa only [req] using clockU
    have leadPaid : upgrade.lead ≤ leadBound := by simpa only [req] using leadU
    exact max_le (clockPaid.trans (le_max_left _ _)) (leadPaid.trans (le_max_right _ _))
  · obtain ⟨history, level, weightRead, powerRead⟩ := read i
    refine ⟨history, by rw [level]; exact Nat.lt_succ_self p.val, weightRead.trans ((numeric (i + M)).2.1), ?_⟩
    rw [powerRead, (numeric (i + M)).1]

#print axioms exists_nestedCutoffAdvance_of_scheduledContinuation
#print axioms exists_nestedCutoffDonor_of_scheduledContinuation

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
