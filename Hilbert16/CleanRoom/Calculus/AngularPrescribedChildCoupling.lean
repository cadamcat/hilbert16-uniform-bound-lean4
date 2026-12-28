import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularCouplePreparedOrigins
import Hilbert16.CleanRoom.Calculus.AngularCoupledJoinFloor
import Hilbert16.CleanRoom.Calculus.AngularIsolationWithRemainder
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularPrescribedChildReply
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The prescribed child rate on the actual coupled reply

The selected earlier donors pay the fresh seam on the literal successor.
The inherited seam and that comparison give a lower rate fixed by the
selected numerical data. Source: 03-separation.tex:959–1115,1211–1287;
04-calculus.tex:42–77,95–158,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C} {p : Fin m} {ell : Space m}

set_option maxHeartbeats 3200000 in
/-- The selected successor pays the child at its actual fresh contour,
keeping the prescribed lower bound for the inherited seam. -/
theorem TerminalWorkingPrefix.couple_prescribed_child
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R : PacketRequest m n k b} (request : P.request = R)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {ε δ κ bound lead : ℝ} {parentReady : TerminalWorkingPrefix D p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R seamDemand p ell a hp ε δ κ bound lead parentReady)
    (prepared : parentReady P) (oldExact : P.source.Exact)
    {parentJoin : ℝ} (parentJoin0 : 0 < parentJoin)
    (parentJoined : ∀ i sign, parentJoin ≤ (P.coupling.coupled.packet i sign).joinPrecision)
    (N : ℕ) {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    (exact : S.Exact) (certified : D.uniform_forward_anchors.certified W S)
    (tailCert : D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)))
    {shift : ℝ} (successor : (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift S)
    (advance : W.backstep + lead ≤ shift) (backstep : W.backstep ≤ R.backstep + shift)
    (refines : (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles W)
    (seamFit : seamDemand.RefinesExceptAngles W)
    (window : R.collarWindowConstant ≤ W.collarWindowConstant) (joins : W.retainedJoins = insert p R.retainedJoins)
    (expressions : ExpressionsKept P.source.family S.family) (phase : UniformGoodContourPhase S.family)
    {oldClock : ℝ} (old : ClockValuesAtMost P.coupling.control.far.threshold oldClock)
    (inherited : ClockValuesAtMost P.coupling.coupled.bounds.threshold oldClock)
    (new : ClockValuesAtMost S.bounds.threshold 0) (own : ClockValuesAtMost S.family.threshold 0)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (tracked : WindowTrackedFamily V near growth S.family S.evaluation)
    {θ side join : ℝ} (theta : S.geometry.epsilon p = θ) (small : θ ≤ ε)
    (sideBound : ∀ i, (S.family.test i).geometry.sideWeight ≤ side) (join0 : 0 < join) (joinBound : join ≤ S.bounds.joinPrecision) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let rate := min (min parentJoin join / 4) (isolationRate a θ δ κ)
    let clock := workingChildClockBound oldClock 0 0 bound
    ∃ Q : UniformCoupling S nextBand (Function.update ell p a),
      2 ≤ W.collarWindowConstant ∧ Q.control.sideWeight = side ∧
      ClockValuesAtMost Q.control.far.threshold clock ∧ ClockValuesAtMost Q.coupled.bounds.threshold clock ∧
      (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold clock ∧
        (Q.control.inner_proxies hp).offset = 0) ∧
      (∀ i sign, rate ≤ (Q.coupled.packet i sign).joinPrecision) ∧
      ∀ i sign q,
        let j := (Q.coupled.packet i sign).sourceBand q
        PieceSourceOrigin S.bounds i sign j ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩
          ((Q.coupled.packet i sign).source q) ∨
        (min (rate / 2) 1) ^ 2 ≤ ((Q.coupled.packet i sign).source q).precision *
          ((Q.coupled.packet i sign).source q).costLower := by
  dsimp only
  have smallAngle (i : ℕ) : (S.family.test i).geometry.epsilon p ≤ ε :=
    ((S.geometry.epsilon_fixed i p).trans theta).le.trans small
  have joinError := fresh P request prepared oldExact N S advance successor tailCert expressions new own exact certified
    seamFit smallAngle tracked
  obtain ⟨Q, hWindow, clocks, boundsClock, proxies, weight, _, joinExact, origins⟩ :=
    P.couple_selected_successor_atNamedContours a hp parentJoin0 parentJoined oldExact N tailCert S requestAnglePos
      (request.symm ▸ refines) (request.symm ▸ window) (request.symm ▸ joins) exact successor
      (request.symm ▸ backstep) expressions phase old inherited new own losses side sideBound δ κ joinError
  let rate := min (min parentJoin join / 4) (isolationRate a θ δ κ)
  let actualRate := min (min parentJoin S.bounds.joinPrecision / 4) (isolationRate a (S.geometry.epsilon p) δ κ)
  have lower : rate ≤ actualRate := by
    dsimp only [rate, actualRate]
    rw [theta]
    exact min_le_min (div_le_div_of_nonneg_right (min_le_min le_rfl joinBound) (by norm_num)) le_rfl
  have actualPos : 0 < actualRate :=
    (Q.coupled.packet 0 true).joinPrecision_positive.trans_eq (joinExact 0 true)
  have isolated : 0 < isolationRate a θ δ κ := by
    rw [← theta]
    exact actualPos.trans_le (min_le_right _ _)
  have rate0 : 0 < rate := lt_min (div_pos (lt_min parentJoin0 join0) (by norm_num)) isolated
  have cost : (min (rate / 2) 1) ^ 2 ≤ (min (actualRate / 2) 1) ^ 2 :=
    pow_le_pow_left₀ (le_min (by positivity) zero_le_one)
      (min_le_min (div_le_div_of_nonneg_right lower (by norm_num)) le_rfl) _
  exact ⟨Q, hWindow, weight, clocks, boundsClock, proxies,
    fun i sign => lower.trans_eq (joinExact i sign).symm,
    fun i sign q => (origins i sign q).imp id (cost.trans ·)⟩

set_option maxHeartbeats 3200000 in
/-- The selected successor pays the child at its actual fresh contour,
keeping the prescribed lower bound for the inherited seam. -/
theorem TerminalWorkingPrefix.couple_prescribed_child_atCutoffs
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R : PacketRequest m n k b} (request : P.request = R)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    {ε δ κ bound lead : ℝ} {parentReady : TerminalWorkingPrefix D p ell → Prop}
    {seamDemand : PacketRequest m n k b}
    (fresh : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R seamDemand p ell a hp ε δ κ bound lead parentReady)
    (prepared : parentReady P) (oldExact : P.source.Exact)
    (N : ℕ) {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    (exact : S.Exact) (certified : D.uniform_forward_anchors.certified W S)
    (tailCert : D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)))
    {shift : ℝ} (successor : (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift S)
    (advance : W.backstep + lead ≤ shift) (backstep : W.backstep ≤ R.backstep + shift)
    (refines : (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles W)
    (seamFit : seamDemand.RefinesExceptAngles W)
    (window : R.collarWindowConstant ≤ W.collarWindowConstant) (joins : W.retainedJoins = insert p R.retainedJoins)
    (expressions : ExpressionsKept P.source.family S.family) (phase : UniformGoodContourPhase S.family)
    {oldClock : ℝ} (old : ClockValuesAtMost P.coupling.control.far.threshold oldClock)
    (inherited : ClockValuesAtMost P.coupling.coupled.bounds.threshold oldClock)
    (new : ClockValuesAtMost S.bounds.threshold 0) (own : ClockValuesAtMost S.family.threshold 0)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (tracked : WindowTrackedFamily V near growth S.family S.evaluation)
    {θ side : ℝ} (theta : S.geometry.epsilon p = θ) (small : θ ≤ ε)
    (sideBound : ∀ i, (S.family.test i).geometry.sideWeight ≤ side)
    (cutoffs : ∀ q : PacketSourceIndex S.bounds.toUniformPacketBounds, q.term.mechanism.joinIndex = none) :
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let clock := workingChildClockBound oldClock 0 0 bound
    ∃ Q : UniformCoupling S nextBand (Function.update ell p a),
      2 ≤ W.collarWindowConstant ∧ Q.control.sideWeight = side ∧
      ClockValuesAtMost Q.control.far.threshold clock ∧ ClockValuesAtMost Q.coupled.bounds.threshold clock ∧
      (∀ hp, ClockValuesAtMost (Q.control.inner_proxies hp).far.threshold clock ∧
        (Q.control.inner_proxies hp).offset = 0) ∧
      PrecedingJoinSourceFloor Q.coupled ((min (isolationRate a θ δ κ / 2) 1) ^ 2) := by
  dsimp only
  have smallAngle (i : ℕ) : (S.family.test i).geometry.epsilon p ≤ ε :=
    ((S.geometry.epsilon_fixed i p).trans theta).le.trans small
  have joinError := fresh P request prepared oldExact N S advance successor tailCert expressions new own exact certified
    seamFit smallAngle tracked
  obtain ⟨Q, hWindow, clocks, boundsClock, proxies, weight, _, _, origins⟩ :=
    P.couple_selected_successor_atNamedContours_withEnteringSeam a hp
      P.coupling.coupled.sourcePrecision_positive P.coupling.coupled.join_precision oldExact N tailCert S requestAnglePos
      (request.symm ▸ refines) (request.symm ▸ window) (request.symm ▸ joins) exact successor
      (request.symm ▸ backstep) expressions phase old inherited new own losses side sideBound δ κ joinError
  refine ⟨Q, hWindow, weight, clocks, boundsClock, proxies, ?_⟩
  rw [← theta]
  apply precedingJoinSourceFloor_of_cutoff_piece_origins S.bounds _ cutoffs
  intro i sign q
  refine (origins i sign q).imp id ?_
  intro source hP previous
  have same : previousLevel (⟨p.val + 1, hp⟩ : Fin m) hP = p := by
    apply Fin.ext
    change p.val + 1 - 1 = p.val
    omega
  exact source.2 (by simpa only [same] using previous)

#print axioms TerminalWorkingPrefix.couple_prescribed_child_atCutoffs

#print axioms TerminalWorkingPrefix.couple_prescribed_child

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
