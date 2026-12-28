import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.EnteringPreparedTargets
import Hilbert16.CleanRoom.Calculus.ExpensiveColumnWindow
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedServedColumnTrials
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared family at expensive sheet columns

A complex Taylor target may be read from several safe columns.
Each such pair has a uniformly short real segment. The old
ordinary service gives one selected family through both inputs
of every ready pair.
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

/-- The two columns of an expensive read. The complex point has
already been selected over the short reference family. -/
def TargetData.ExpensivePair (T : TargetData C (order + 3) J M E N A κ) (a : κ) (u : ℝ) : Prop :=
  let test := A.test (T.member a)
  let z := T.point a
  test.geometry.commonStart < u ∧ ColumnPoint test u (T.sign a) (T.band a) z ∧
    ((test.geometry.determination (T.sign a) (T.band a)).scale (T.band a) z).re < test.path.enteringExceptional (T.band a)

/-- At the earlier cut, a fitted ordinary probe serves expensive pairs
whose real centres are in its smaller part. The probe's larger closure
bounds the interpolating strips, and the original real segment supplies
the derivative estimate at the paired safe column.
Source: `04-calculus.tex:42–77,795–869,927–939`. -/
theorem exists_prepared_expensive_column_trials_onRoom (chart : WideChart C) {Seq : FlagSequence F} (sat : Saturated Seq)
    {T : TargetData chart.chart (order + 3) J M E N A κ}
    (service : WindowServesStartsAt chart.chart mark order power near jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep + reserve < W.backstep)
    (rooms : A.InAngularRooms) (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F)
    {inner : ℝ} (less : inner < power) (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ inner)
    (paths : ∀ i, (D.reference.test i).path = (A.test i).path)
    (opened : IsOpen near') (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ chart.chart.ordinaryDomain)
    (fit : near' ⊆ near) (oldRoom : near' ⊆ W.ordinary.larger)
    {span step : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (early : span + step + 3 ≤ reserve)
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
        (S : WindowFrameServing chart.chart mark power W Y),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = (T.point (pick a)).re - span) ∧
        (∀ a, Y.sign a = T.sign (pick a) ∧ Y.band a = T.band (pick a) ∧ Y.point a = T.point (pick a)) ∧
        (∀ a, Y.input a = Fin.append (T.target (pick a))
          (fun l => Complex.exp ((A.test (T.member (pick a))).path.freeLog (T.point (pick a)) l))) ∧
        (∀ a, Y.tests.reference a (u a) = T.curve (pick a) (u a)) ∧
        (∀ a, T.ExpensivePair (pick a) (u a) ∧ |u a - (T.point (pick a)).re| ≤ W.safeIntervalLength ∧
          |u a - (T.point (pick a)).re| ≤ 1) ∧
        ∀ a u₀, T.ExpensivePair a u₀ → H.Ready (A.test (T.member a)).path (T.point a).re →
          ∃ j, pick j = a ∧ u j = u₀ := by
  obtain ⟨Hwindow, commonWindow, modulus, window⟩ := exists_expensive_column_window A rooms W.safeIntervalLength_positive
  have fitBox : closure probe.larger ⊆ near' ∩ {z | (fun j => (z j).re) ∈ chart.chart.ordinaryDomain} :=
    fun z hz => ⟨probeFit hz, ordinary z (probeFit hz)⟩
  obtain ⟨Hprep, height, commonPrep, height0, prep⟩ :=
    exists_prepared_entering_targets_onRoom chart sat D shape (step := span + step) (by linarith) (by linarith)
      probe fitBox orders M0 E0
  have shrink : Tendsto (fun v => A.commonBound ^ 2 * Real.exp (-v)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (A.commonBound ^ 2)
  obtain ⟨L, small⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds (lt_min height0 one_pos)))
  obtain ⟨Hclock, commonClock, clockReady⟩ := exists_commonFar_clock A L
  let base : RateThreshold m := ⟨Hwindow.comparisons ++ Hcurve.comparisons ++ Hprep.comparisons ++ Hclock.comparisons⟩
  let ζ := {v : κ × ℝ // T.ExpensivePair v.1 v.2 ∧ base.Ready (A.test (T.member v.1)).path (T.point v.1).re}
  let source (a : ζ) := a.val.1
  let column (a : ζ) := a.val.2
  let data := T.reindex source
  have readings (a : ζ) :
      Hwindow.Ready (A.test (T.member (source a))).path (T.point (source a)).re ∧
      Hcurve.Ready (A.test (T.member (source a))).path (T.point (source a)).re ∧
      Hprep.Ready (A.test (T.member (source a))).path (T.point (source a)).re ∧
      Hclock.Ready (A.test (T.member (source a))).path (T.point (source a)).re := by
    obtain ⟨rest, clock⟩ := (RateThreshold.ready_append ⟨Hwindow.comparisons ++ Hcurve.comparisons ++ Hprep.comparisons⟩ Hclock).mp a.property.2
    obtain ⟨rest, prepare⟩ := (RateThreshold.ready_append ⟨Hwindow.comparisons ++ Hcurve.comparisons⟩ Hprep).mp rest
    obtain ⟨win, jets⟩ := (RateThreshold.ready_append Hwindow Hcurve).mp rest
    exact ⟨win, jets, prepare, clock⟩
  have low (a : ζ) : |(data.point a).im| ≤ min height 1 := by
    have cut := (A.test (T.member (source a))).cut_lt_re_of_mem_room (T.usable (source a)).1
    exact (roomHeight_le A (T.usable (source a)).1).trans (small _ (clockReady _ _ cut (readings a).2.2.2))
  have windowAt (a : ζ) : |column a - (data.point a).re| ≤ W.safeIntervalLength ∧
      |column a - (data.point a).re| ≤ 1 ∧ |column a - (data.point a).re| ≤ modulus.value (data.point a).re :=
    window _ _ _ _ _ a.property.1.1 (T.usable (source a)) (readings a).1 a.property.1.2.1 a.property.1.2.2
  obtain ⟨raw, narrow⟩ := prep data (fun a => (readings a).2.2.1) (fun a => centre (source a))
    (fun a => (low a).trans (min_le_left _ _)) (slow.reindex source)
  have curveAt (a : ζ) := curve (source a) (column a) a.property.1 (readings a).2.1 (windowAt a).2.1
  obtain ⟨H', common', ν, select, Y, S, floor, start, places, input, real, covers⟩ :=
    raw.exists_served_column_trials service weight joins jet taylor backstep angular shape less powers paths probe.larger_compact_closure opened probeFit
      ordinary fit oldRoom narrow column (fun a => (low a).trans (min_le_right _ _)) (fun a => (windowAt a).2.1)
      modulus (fun a => (windowAt a).2.2) B0 (fun a j t h => (curveAt a t h j).1) (fun a j t h => (curveAt a t h j).2)
      span0 step0 stepLead early
  refine ⟨⟨base.comparisons ++ H'.comparisons⟩, (((commonWindow.append commonCurve).append commonPrep).append commonClock).append common',
    ν, source ∘ select, column ∘ select, Y, S, floor, start, places, input, real,
    fun a => ⟨(select a).property.1, (windowAt (select a)).1, (windowAt (select a)).2.1⟩, ?_⟩
  intro a u pair ready
  obtain ⟨initial, later⟩ := (RateThreshold.ready_append base H').mp ready
  let b : ζ := ⟨(a, u), pair, initial⟩
  obtain ⟨j, eq⟩ := covers b later
  exact ⟨j, congrArg source eq, congrArg column eq⟩

/-- Choose the old trials through all expensive pairs whose
targets pass the given geometric gate. -/
theorem exists_prepared_expensive_column_trials (chart : WideChart C) {Seq : FlagSequence F} (sat : Saturated Seq)
    {T : TargetData chart.chart (order + 3) J M E N A κ}
    (service : WindowServesStartsAt chart.chart mark order power near jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep + reserve < W.backstep)
    (rooms : A.InAngularRooms) (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F)
    {inner : ℝ} (less : inner < power) (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ inner)
    (paths : ∀ i, (D.reference.test i).path = (A.test i).path)
    (opened : IsOpen near') (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ chart.chart.ordinaryDomain)
    (fit : near' ⊆ near) (oldRoom : near' ⊆ W.ordinary.larger)
    {span step radius : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (early : span + step + 3 ≤ reserve)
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
        (S : WindowFrameServing chart.chart mark power W Y),
        FloorAfterStarts S.actual ∧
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
  exact exists_prepared_expensive_column_trials_onRoom (T := T) (D := D) chart sat service weight joins
    jet taylor backstep rooms angular shape less powers paths opened ordinary fit oldRoom span0 step0
    stepLead early probe probeFit orders M0 E0 commonCurve B0 curve slow centre

#print axioms exists_prepared_expensive_column_trials_onRoom
#print axioms exists_prepared_expensive_column_trials

end Hilbert16.CleanRoom
