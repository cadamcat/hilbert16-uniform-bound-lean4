import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetColumnSelection
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.ReservedWindowColumnSelection
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerOrderCut
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared sheet columns at the order of the real sweep

The earlier column trials are served at the order of the old
sweeps. Their restrictions keep the chart, marked inputs and
actual working request of the old list.
Source: `03-separation.tex:91–124,149–172`;
`04-calculus.tex:46–77,101–127,795–855,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Series
open scoped ContDiff Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ} {near near' : Set (ComplexSpace n)}
  {order jets J : ℕ} {M E : ℝ} {N : Set (Space n)}
  {T : TargetData C (order + 3) J M E N A κ} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {D : PreparedReferenceData A reserve nonnegative}

private theorem refines_column_reserve (Q : PacketRequest m n k b) {oldReserve : ℝ} (old0 : 0 ≤ oldReserve) :
    Q.Refines (Q.withBackstep (Q.backstep + oldReserve) (le_add_of_nonneg_right old0)) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_add_of_nonneg_right old0, subset_rfl, subset_rfl, fun _ h => h⟩

/-- Use a fitted ordinary probe to prepare the paired strips at the
selected sweep order. The earlier sweep family keeps the same free
paths and starts as the family restricted to the old reading order.
Source: `03-separation.tex:91–124,149–172`;
`04-calculus.tex:101–127,795–869,1077–1086`. -/
theorem exists_prepared_expensive_column_trials_atSweepOrder_onRoom (chart : WideChart C) {Seq : FlagSequence F} (sat : Saturated Seq)
    {T : TargetData chart.chart (order + 3) J M E N A κ}
    {oldReserve span : ℝ} (old0 : 0 ≤ oldReserve) (sweepOrder : ℕ)
    (fitBack : W.Refines (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)))
    {depth : RayDepth chart.chart}
    (service : WindowServesRoomsAt chart.chart mark order power near depth jets
      ((W.forSweepOrder sweepOrder).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep + span ≤ W.backstep)
    (rooms : A.InAngularRooms) (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F)
    {inner : ℝ} (less : inner < power) (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ inner)
    (paths : ∀ i, (D.reference.test i).path = (A.test i).path)
    (opened : IsOpen near') (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ chart.chart.ordinaryDomain)
    (fit : near' ⊆ near) (oldRoom : near' ⊆ W.ordinary.larger)
    {step : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (early : span + oldReserve + step + 3 ≤ reserve)
    (probe : OrdinaryRoom n b) (probeFit : closure probe.larger ⊆ near')
    (orders : order + 3 ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E)
    {Hcurve : RateThreshold m} (commonCurve : CommonFar A Hcurve) {B : ℝ} (B0 : 0 ≤ B)
    (curve : ∀ a u, T.ExpensivePair a u → Hcurve.Ready (A.test (T.member a)).path (T.point a).re →
      |u - (T.point a).re| ≤ 1 → ∀ t ∈ uIcc (T.point a).re u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => T.curve a s j) t ∧
        ‖realJet (order + 4) (fun s => (T.curve a s j : ℂ)) t‖ ≤ B)
    (slow : T.Slow) (centre : ∀ a, Blueprint.complexify (T.curve a (T.point a).re) ∈ probe.smaller) :
    ∃ (H : RateThreshold m), CommonFar A H ∧
      ∃ (ν : Type) (pick : ν → κ) (u : ν → ℝ)
        (Y : WindowFrameTrials chart.chart near' order (D.reference.reindex (T.member ∘ pick)))
        (S : WindowFrameServing chart.chart mark power W Y)
        (long : WindowFrameServing chart.chart mark power
          (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) Y)
        (high : WindowFrameServing chart.chart mark power
          ((W.forSweepOrder sweepOrder).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) Y),
        FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ i, (high.actual.test i).path = (long.actual.test i).path) ∧
        (∀ i, (high.actual.test i).geometry.commonStart = (long.actual.test i).geometry.commonStart) ∧
        (∀ a, (S.actual.test a).geometry.commonStart = (T.point (pick a)).re - span) ∧
        (∀ a, Y.sign a = T.sign (pick a) ∧ Y.band a = T.band (pick a) ∧ Y.point a = T.point (pick a)) ∧
        (∀ a, Y.input a = Fin.append (T.target (pick a))
          (fun l => Complex.exp ((A.test (T.member (pick a))).path.freeLog (T.point (pick a)) l))) ∧
        (∀ a, Y.tests.reference a (u a) = T.curve (pick a) (u a)) ∧
        (∀ a, T.ExpensivePair (pick a) (u a) ∧ |u a - (T.point (pick a)).re| ≤ W.safeIntervalLength ∧
          |u a - (T.point (pick a)).re| ≤ 1) ∧
        ∀ a u₀, T.ExpensivePair a u₀ → H.Ready (A.test (T.member a)).path (T.point a).re →
          ∃ j, pick j = a ∧ u j = u₀ := by
  let Q := W.forSweepOrder sweepOrder
  obtain ⟨H, common, ν, pick, u, Y, shortHigh, high, floor, same, starts, places, input, real, pairs, hit⟩ :=
    exists_prepared_expensive_column_trials_reserved_onRoom (W := Q) (T := T) (D := D) chart sat old0
      (refines_column_reserve Q old0) service weight joins jet taylor backstep rooms angular shape less powers
      paths opened ordinary fit oldRoom span0 step0 stepLead early probe probeFit orders M0 E0 commonCurve B0 curve slow centre
  let W₀ := W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
  have enlarge : W₀.forSweepOrder sweepOrder = Q.withBackstep (Q.backstep + oldReserve) (le_add_of_nonneg_right old0) := rfl
  have fitHigh : W₀.Refines (Q.withBackstep (Q.backstep + oldReserve) (le_add_of_nonneg_right old0)) :=
    enlarge ▸ W₀.refines_forSweepOrder sweepOrder
  have late (i : ν) : (high.actual.test i).workingAnchor - W.backstep < (Y.point i).re := by
    have cut := (shortHigh.actual.test i).geometry_backstep
    rw [starts i, same] at cut
    change (T.point (pick i)).re - span = (high.actual.test i).workingAnchor - W.backstep at cut
    rw [(places i).2.2, ← cut]
    linarith
  let long := high.atLowerOrderCut fitHigh rfl
    (show W₀.taylorOrder ≤ Q.jetOrder from (le_max_right _ _).trans (le_max_right _ _))
    (fun i => (sub_le_sub_left (le_add_of_nonneg_right old0) _).trans_lt (late i))
  let S := long.atReadingCut (reserve0 := old0) fitBack late
  have sameStart (i : ν) : (high.actual.test i).geometry.commonStart = (long.actual.test i).geometry.commonStart := by
    rw [(high.actual.test i).geometry_backstep, (long.actual.test i).geometry_backstep]
    rfl
  refine ⟨H, common, ν, pick, u, Y, S, long, high, fun i u h => floor i u ((sameStart i).trans_lt h), rfl,
    fun _ => rfl, sameStart, ?_, places, input, real, pairs, hit⟩
  intro i
  have h := (shortHigh.actual.test i).geometry_backstep
  rw [starts i, same] at h
  exact h.symm

/-- Serve all ready expensive pairs on the selected earlier interval
and keep the exact two inputs at the old reading cut. -/
theorem exists_prepared_expensive_column_trials_atSweepOrder (chart : WideChart C) {Seq : FlagSequence F} (sat : Saturated Seq)
    {T : TargetData chart.chart (order + 3) J M E N A κ}
    {oldReserve span : ℝ} (old0 : 0 ≤ oldReserve) (sweepOrder : ℕ)
    (fitBack : W.Refines (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)))
    {depth : RayDepth chart.chart}
    (service : WindowServesRoomsAt chart.chart mark order power near depth jets
      ((W.forSweepOrder sweepOrder).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep + span ≤ W.backstep)
    (rooms : A.InAngularRooms) (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F)
    {inner : ℝ} (less : inner < power) (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ inner)
    (paths : ∀ i, (D.reference.test i).path = (A.test i).path)
    (opened : IsOpen near') (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ chart.chart.ordinaryDomain)
    (fit : near' ⊆ near) (oldRoom : near' ⊆ W.ordinary.larger)
    {step radius : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (early : span + oldReserve + step + 3 ≤ reserve)
    (radius0 : 0 < radius) (ballFit : ball (Blueprint.complexify b) radius ⊆ near')
    (orders : order + 3 ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E)
    {Hcurve : RateThreshold m} (commonCurve : CommonFar A Hcurve) {B : ℝ} (B0 : 0 ≤ B)
    (curve : ∀ a u, T.ExpensivePair a u → Hcurve.Ready (A.test (T.member a)).path (T.point a).re →
      |u - (T.point a).re| ≤ 1 → ∀ t ∈ uIcc (T.point a).re u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => T.curve a s j) t ∧
        ‖realJet (order + 4) (fun s => (T.curve a s j : ℂ)) t‖ ≤ B)
    (slow : T.Slow) (centre : ∀ a, Blueprint.complexify (T.curve a (T.point a).re) ∈ ball (Blueprint.complexify b) (radius / 3)) :
    ∃ (H : RateThreshold m), CommonFar A H ∧
      ∃ (ν : Type) (pick : ν → κ) (u : ν → ℝ)
        (Y : WindowFrameTrials chart.chart near' order (D.reference.reindex (T.member ∘ pick)))
        (S : WindowFrameServing chart.chart mark power W Y)
        (long : WindowFrameServing chart.chart mark power
          (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) Y)
        (high : WindowFrameServing chart.chart mark power
          ((W.forSweepOrder sweepOrder).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) Y),
        FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ i, (high.actual.test i).path = (long.actual.test i).path) ∧
        (∀ i, (high.actual.test i).geometry.commonStart = (long.actual.test i).geometry.commonStart) ∧
        (∀ a, (S.actual.test a).geometry.commonStart = (T.point (pick a)).re - span) ∧
        (∀ a, Y.sign a = T.sign (pick a) ∧ Y.band a = T.band (pick a) ∧ Y.point a = T.point (pick a)) ∧
        (∀ a, Y.input a = Fin.append (T.target (pick a))
          (fun l => Complex.exp ((A.test (T.member (pick a))).path.freeLog (T.point (pick a)) l))) ∧
        (∀ a, Y.tests.reference a (u a) = T.curve (pick a) (u a)) ∧
        (∀ a, T.ExpensivePair (pick a) (u a) ∧ |u a - (T.point (pick a)).re| ≤ W.safeIntervalLength ∧
          |u a - (T.point (pick a)).re| ≤ 1) ∧
        ∀ a u₀, T.ExpensivePair a u₀ → H.Ready (A.test (T.member a)).path (T.point a).re →
          ∃ j, pick j = a ∧ u j = u₀ := by
  have small : 0 < radius / 3 := by linarith
  let probe := concentricRoom b small
  have boxed : closure probe.larger ⊆ closedBall (Blueprint.complexify b) (2 * (radius / 3)) :=
    closure_ball_subset_closedBall
  have probeFit : closure probe.larger ⊆ near' :=
    boxed.trans ((closedBall_subset_ball (by linarith)).trans ballFit)
  exact exists_prepared_expensive_column_trials_atSweepOrder_onRoom (T := T) (D := D) chart sat old0
    sweepOrder fitBack service weight joins jet taylor backstep rooms angular shape less powers paths
    opened ordinary fit oldRoom span0 step0 stepLead early probe probeFit orders M0 E0 commonCurve B0 curve slow centre

#print axioms exists_prepared_expensive_column_trials_atSweepOrder_onRoom
#print axioms exists_prepared_expensive_column_trials_atSweepOrder

end Hilbert16.CleanRoom
