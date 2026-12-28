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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularCriticalPieceFloors
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedCoupling
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDonorUpgrade
import Hilbert16.CleanRoom.Calculus.AngularMeasuredIsolationSchedule
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixCharges
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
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
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The measured donor in nested prescribed rooms

The working child is chosen on the actual word datum. Its physical
piece charges and selected angles give the earlier-child upgrade at
the fixed numerical rate.
Source: 03-separation.tex:959–1115,1236–1287,1335–1427;
04-calculus.tex:417–429,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- The selected answer delivers the earlier-child donor with one
positive rate on its measured pieces, uniformly over its tracked tests. -/
theorem PreparedWindowWordFrame.exists_nestedPrescribedDonorAtRates (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead) (old0 : 0 ≤ old)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix P.datum p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := P.chart) (near := P.near) (growth := growth)
      R seamDemand p ell c hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell c requestAngle requestAnglePos).RefinesExceptAngles (P.answers.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.answers.working answer))
    (window : R.collarWindowConstant ≤ (P.answers.working answer).collarWindowConstant)
    (joins : (P.answers.working answer).retainedJoins = insert p R.retainedJoins)
    {parentJoin source join rawRate : ℝ} (parentJoin0 : 0 < parentJoin) (join0 : 0 < join)
    (precise : P.answers.PreciseAtWithCharges answer angle source join
      (prefixPieceCharge C (criticalPieceLabels ⟨p.val + 1, hp⟩ (Function.update ell p c)) rawRate))
    (e σ sumAngles acoef : ℝ) (e0 : 0 < e) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (acoef0 : 0 < acoef)
    (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (raw : σ ≤ rawRate / 2) (angles : ∀ j ≤ p, e ≤ angle j) (angleSum : (∑ j, angle j) ≤ sumAngles)
    (seam : σ ≤ (min ((min (min parentJoin join / 4) (isolationRate c (angle p) δ κ)) / 2) 1) ^ 2) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let rate := weightedUpgradeRate m σ e (3 * (Real.exp 1 + 1)) 6 acoef
      (∑ h, ∑ l, |F.coefficient h l|) sumAngles
    ∃ (shift clock weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (Q : TerminalWorkingPrefix P.datum p ell) (O : OrdinaryRoom n b) (side : ℝ) (oldAngles : Fin m → ℝ),
        WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power parentJoin oldAngles Q →
        O.larger ⊆ (P.answers.admission answer).ordinary.larger → parentReady Q →
        (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
        (∀ j ∈ Q.request.retainedJoins, angle j = oldAngles j) →
        (∀ j ∉ Q.request.retainedJoins, 2 * angle j ≤ oldAngles j) →
        side + 1 ≤ sideFloor →
        ∃ (N M : ℕ) (Q' : TerminalWorkingPrefix P.datum p ell)
          (donor T : TerminalWorkingPrefix P.datum nextBand (Function.update ell p c))
          (U : WorkingChildUpgrade Q' c),
          WorkingPrefixTail Q Q' (M + N) ∧ WorkingPrefixTail donor T M ∧
          WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power parentJoin oldAngles Q' ∧
          rate ≤ U.precision ∧ e ≤ U.epsilon ∧ max (clockValue U.far) U.lead ≤ clock ∧
          CofinalRoomAdvance Q.source donor.source N shift ∧
          ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧ p < (U.upgrade i).contourLevel ∧
            (U.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (U.upgrade i).selected.geometry.sidePower := by
  dsimp only
  obtain ⟨shift, weight, shift0, sided, child⟩ :=
    PreparedWindowWordFrame.exists_coupledChild_atNestedVector P answer word before p ell c hp angle angle0 capped
      power sideFloor low high small lead0 requestAnglePos fresh demand seamFit window joins parentJoin0 join0 precise
  let W := P.answers.working answer
  let v := workingChildClockBound old 0 0 bound
  let clockBound := max 0 (max old (selectedUpgradeClock v W.safeIntervalLength
    P.datum.uniform_forward_anchors.rateConstant (p.val + 1) + 4))
  let leadBound := shift + selectedUpgradeMargin v W.backstep W.safeIntervalLength
    P.datum.uniform_forward_anchors.rateConstant (p.val + 1) + 4
  have v0 : 0 ≤ v := old0.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨shift, max clockBound leadBound, weight, shift0, sided, ?_⟩
  intro Q O side oldAngles state fits ready closed heldAngles freshAngles sideMargin
  obtain ⟨strip, box, tracked, within⟩ := state.strips
  obtain ⟨N, donor, req, exact, moved, control, packet, inner, _, origins, strips, held, numeric, _, _, charges⟩ :=
    child Q state.request ready state.exact state.join_bound state.control_clock state.packet_clock state.family_clock
      state.marked tracked (within.trans fits) closed
      (fun i j hj => (heldAngles j hj).trans (state.fixed_angles i j).symm)
      (fun i j hj => (freshAngles j hj).trans_eq (state.fixed_angles i j).symm)
      (fun i => (add_le_add_left (state.side_bound i) 1).trans (sideMargin.trans sided)) state.power_bound
  have parentCert (n : ℕ) : P.datum.uniform_forward_anchors.certified Q.request
      (Q.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) := by
    obtain ⟨oldAnswer, req, _⟩ := (P.certify Q.request Q.source).mp Q.certified
    exact (P.certify _ _).mpr ⟨oldAnswer, req, state.marked.reindex _⟩
  have donorCert (n : ℕ) : P.datum.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    (P.certify _ _).mpr ⟨answer, req.symm, held.reindex _⟩
  have freeRules i : FollowsFreeRules (donor.source.family.test i).path := (strips.explicit i).tuned.follows
  have donorAngles i j (hj : j ≤ p) : e ≤ (donor.source.family.test i).geometry.epsilon j :=
    (angles j hj).trans_eq (congrFun (numeric i).2.2.symm j)
  have original : OriginalCriticalPieceFloor donor.source.bounds ⟨p.val + 1, hp⟩ (Function.update ell p c) (2 * σ) := by
    have on := OriginalCriticalPieceFloor.of_atomCharges donor.source.bounds (fun _ h => h) charges
    intro q band atom asked dir mechanism active
    refine le_trans ?_ (on q band atom asked dir mechanism active)
    linarith only [raw]
  have measured := critical_coupled_floors_of_original donor.source.bounds
    (fun i sign q => (origins i sign q).imp id (seam.trans ·)) original
  have capSum : ∑ j, donor.coupling.control.epsilon j ≤ sumAngles := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) angleSum
    rw [← donor.coupling.control.epsilon_fixed 0 j]
    exact (congrFun (numeric 0).2.2 j).le
  have zero' : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero zero
  obtain ⟨M, Q', upgrade, T, tail, _, joinRate, clockU, leadU, angleU, decay, donorTail, read⟩ :=
    earlierUpgrade_on_workingCut_withMeasuredRates Q c hp donor
      moved.path moved.lift state.exact exact parentCert donorCert P.regime
      freeRules zero zero' v0 shift0 moved.anchor state.listed
      state.control_clock control packet (fun j => (inner j).1) (fun j => (inner j).2)
      e0 donorAngles acoef0 coeff σ0 σ1 measured.1 measured.2 capSum
  refine ⟨N, M, Q', donor, T, upgrade, tail, donorTail, state.on_tail tail joinRate,
    decay, angleU, ?_, moved, fun i => ?_⟩
  · have clockPaid : clockValue upgrade.far ≤ clockBound := by simpa only [req] using clockU
    have leadPaid : upgrade.lead ≤ leadBound := by simpa only [req] using leadU
    exact max_le (clockPaid.trans (le_max_left _ _)) (leadPaid.trans (le_max_right _ _))
  · obtain ⟨history, level, weightRead, powerRead⟩ := read i
    refine ⟨history, by rw [level]; exact Nat.lt_succ_self p.val, weightRead.trans ((numeric (i + M)).2.1), ?_⟩
    rw [powerRead, (numeric (i + M)).1]

set_option maxHeartbeats 6500000 in
/-- The selected cutoff reply gives the measured donor at the entering seam. -/
theorem exists_nestedCutoffDonor_of_recordedContinuation
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (answer : P.Answer) (recorded : RecordedCutoffContinuation V near D P answer)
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
    exists_coupledCutoffChild_of_recordedSuccessors V near D P answer before p ell c hp angle power sideFloor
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

set_option maxHeartbeats 6500000 in
/-- The selected cutoff reply gives the measured donor at the entering seam. -/
theorem PreparedWindowWordFrame.exists_nestedPrescribedDonorAtCutoffs (P : PreparedWindowWordFrame C growth)
    (answer : P.answers.Answer) (word : [] ∈ (P.answers.working answer).derivatives)
    {R : PacketRequest m n k b} (before : R.backstep < (P.answers.admission answer).backstep)
    (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j) (capped : ∀ j, angle j ≤ (P.answers.admission answer).maximumJoinEpsilon j)
    (power sideFloor : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    {ε δ κ bound lead old : ℝ} (small : angle p ≤ ε) (lead0 : 0 ≤ lead) (old0 : 0 ≤ old)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {parentReady : TerminalWorkingPrefix P.datum p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := P.chart) (near := P.near) (growth := growth)
      R seamDemand p ell c hp ε δ κ bound lead parentReady)
    (demand : (childRequestAtNamed C R p ell c requestAngle requestAnglePos).RefinesExceptAngles (P.answers.working answer))
    (seamFit : seamDemand.RefinesExceptAngles (P.answers.working answer))
    (window : R.collarWindowConstant ≤ (P.answers.working answer).collarWindowConstant)
    (joins : (P.answers.working answer).retainedJoins = insert p R.retainedJoins)
    (precise : P.answers.PreciseAtWithCutoffs answer angle 0 0)
    (e σ sumAngles acoef : ℝ) (e0 : 0 < e) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (acoef0 : 0 < acoef)
    (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (angles : ∀ j ≤ p, e ≤ angle j) (angleSum : (∑ j, angle j) ≤ sumAngles)
    (seam : σ ≤ (min (isolationRate c (angle p) δ κ / 2) 1) ^ 2) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let rate := weightedUpgradeRate m σ e (3 * (Real.exp 1 + 1)) 6 acoef
      (∑ h, ∑ l, |F.coefficient h l|) sumAngles
    ∃ (shift clock weight : ℝ), 0 ≤ shift ∧ sideFloor ≤ weight ∧
      ∀ (Q : TerminalWorkingPrefix P.datum p ell) (O : OrdinaryRoom n b) (side : ℝ) (oldAngles : Fin m → ℝ),
        WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 oldAngles Q →
        O.larger ⊆ (P.answers.admission answer).ordinary.larger → parentReady Q →
        (∀ i j : Fin m, i ≤ j → j ∈ Q.request.retainedJoins → i ∈ Q.request.retainedJoins) →
        (∀ j ∈ Q.request.retainedJoins, angle j = oldAngles j) →
        (∀ j ∉ Q.request.retainedJoins, 2 * angle j ≤ oldAngles j) →
        side + 1 ≤ sideFloor →
        ∃ (N M : ℕ) (Q' : TerminalWorkingPrefix P.datum p ell)
          (donor T : TerminalWorkingPrefix P.datum nextBand (Function.update ell p c))
          (U : WorkingChildUpgrade Q' c),
          WorkingPrefixTail Q Q' (M + N) ∧ WorkingPrefixTail donor T M ∧
          WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 oldAngles Q' ∧
          rate ≤ U.precision ∧ e ≤ U.epsilon ∧ max (clockValue U.far) U.lead ≤ clock ∧
          CofinalRoomAdvance Q.source donor.source N shift ∧
          ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧ p < (U.upgrade i).contourLevel ∧
            (U.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (U.upgrade i).selected.geometry.sidePower := by
  exact exists_nestedCutoffDonor_of_recordedContinuation P.chart P.near P.datum P.answers answer
    (PreparedWindowWordFrame.recordedCutoffContinuation P answer word) (PreparedWindowWordFrame.trackedCertificatesOnTails P) P.regime before p ell c hp zero
    angle angle0 capped power sideFloor low high small lead0 old0 requestAnglePos fresh demand seamFit window joins
    precise e σ sumAngles acoef e0 σ0 σ1 acoef0 coeff angles angleSum seam

#print axioms exists_nestedCutoffDonor_of_recordedContinuation
#print axioms PreparedWindowWordFrame.exists_nestedPrescribedDonorAtCutoffs
#print axioms PreparedWindowWordFrame.exists_nestedPrescribedDonorAtRates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
