import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTrialBoxes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Comparison of the record derivative at the corrected input -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}


open private Coordinates.correction_near from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTrialBoxes

variable (Z : R.result.Correction)

theorem derivative_motion :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop,
      let x : Space (R.result.n+R.result.k) := Z.result.anchors.point a
      let y := R.pair.comparisonPoint (Z.index a)
      ‖fderiv ℝ R.complete.map x - fderiv ℝ R.complete.map y‖ ≤ B * dist x y := by
  obtain ⟨B, pos, jets⟩ := R.forward 2
  let x : ℕ → Space (R.result.n+R.result.k) := Z.result.anchors.point
  let y := R.pair.comparisonPoint ∘ Z.index
  have left : R.result.NearSamples Z.index y :=
    fun r hr => Z.strict.tendsto_atTop.eventually (R.pair.comparison_near r hr)
  have right : R.result.NearSamples Z.index x := Coordinates.correction_near Z
  let δ (a : ℕ) := dist (x a) (y a) + R.trialWidth (Z.index a)
  have close : Tendsto (fun a => dist (x a) (y a)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [left _ (half_pos hε), right _ (half_pos hε)] with a h g
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (mem_ball.mp g.1) (mem_ball.mp h.1)).trans_eq (add_halves ε))
  have small : Tendsto δ atTop (𝓝 0) := by
    have h := close.add (R.trial_small.comp Z.strict.tendsto_atTop)
    rw [add_zero] at h
    exact h
  refine ⟨B, pos, ?_⟩
  filter_upwards [left.on_balls Z.strict small (R.pair.uncut.source_inside.and jets),
    left 1 one_pos, right 1 one_pos] with a on l h
  let V := ball (y a) (δ a) ∩ frozenSlice R.result.oldFree y a
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have lt : dist (x a) (y a) < δ a := lt_add_of_pos_right _ (Real.exp_pos _)
  have start : y a ∈ V := ⟨mem_ball_self (dist_nonneg.trans_lt lt), fun _ => rfl⟩
  have stop : x a ∈ V := ⟨mem_ball.mpr lt, fun j => (h.2 j).trans (l.2 j).symm⟩
  have diff : ∀ u ∈ V, DifferentiableAt ℝ (fderiv ℝ R.complete.map) u := fun u hu =>
    (R.complete.analytic u (on u hu).1).fderiv.differentiableAt
  have bound : ∀ u ∈ V, ‖fderiv ℝ (fderiv ℝ R.complete.map) u‖ ≤ B := by
    intro u hu
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (on u hu).2 2 (by decide) le_rfl
  change _ ≤ B * dist (x a) (y a)
  rw [dist_eq_norm]
  exact convex.norm_image_sub_le_of_norm_fderiv_le diff bound start stop

theorem trial_column (member : p ∈ E.path) (positive : 1 ≤ order) :
    ∀ᶠ a in atTop, ∀ v, ∀ i, retainedRow p i →
      |fderiv ℝ R.complete.map (R.pair.comparisonPoint a) v (row X i) -
        fderiv ℝ p.input (E.anchors.point (R.pair.clock a)) (R.pair.input v) i| ≤
          R.trialWidth a ^ target * ‖v‖ := by
  filter_upwards [R.pair.comparison_limit.eventually (R.scalar_comparison member positive),
    R.pair.comparison_limit.eventually (R.free_partial member)] with a h free v i hi
  rw [← R.pair.comparison_selected]
  induction i using Fin.addCases with
  | left k =>
    rw [row, selectIndex, Fin.addCases_left]
    exact (h k _ (hi k rfl) rfl).2 v
  | right k =>
    rw [row, selectIndex, Fin.addCases_right, free, sub_self, abs_zero]
    have pos : 0 < R.trialWidth a := Real.exp_pos _
    positivity

variable {R} (C : R.Coordinates q d)

set_option maxHeartbeats 850000 in
/-- The derivative of each retained entry at the corrected point
is compared with the derivative at the actual earlier sample.
Both the Taylor error and the change of evaluation point are
paid from the announced precision.
Source: `05-elimination.tex:319–345,367–400,898–941`. -/
theorem Coordinates.corrected_columns (member : p ∈ E.path) (positive : 1 ≤ order)
    {N t : ℕ} {M : ℝ} (pos : 0 < M) (depth : t ≤ target)
    (points : ∀ a, C.Corrected N t M (Z.index a) (Z.result.anchors.point a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop, ∀ v, ∀ i, retainedRow p i →
      |fderiv ℝ R.complete.map (Z.result.anchors.point a) v (row X i) -
        fderiv ℝ p.input (E.anchors.point (R.pair.clock (Z.index a))) (R.pair.input v) i| ≤
          B * R.trialWidth (Z.index a) ^ t * ‖v‖ := by
  obtain ⟨B, hB, on⟩ := R.derivative_motion Z
  refine ⟨B*M+1, by positivity, ?_⟩
  filter_upwards [on, Z.strict.tendsto_atTop.eventually (R.trial_column member positive),
    Z.strict.tendsto_atTop.eventually (R.trial_small.eventually (ge_mem_nhds one_pos))] with a motion col low v i hi
  let x : Space (R.result.n+R.result.k) := Z.result.anchors.point a
  let y := R.pair.comparisonPoint (Z.index a)
  let w := R.trialWidth (Z.index a)
  have hw : 0 < w := Real.exp_pos _
  have estimate : ‖fderiv ℝ R.complete.map x - fderiv ℝ R.complete.map y‖ ≤ B*M*w^t := by
    rw [mul_assoc]
    exact motion.trans (mul_le_mul_of_nonneg_left ((points a).displacement.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le low (by omega)) pos.le)) hB.le)
  rw [add_mul, one_mul, add_mul]
  refine (abs_sub_le _ (fderiv ℝ R.complete.map y v (row X i)) _).trans
    (add_le_add ?_ ((col v i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hw.le low depth) (norm_nonneg _))))
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm ((fderiv ℝ R.complete.map x - fderiv ℝ R.complete.map y) v) (row X i)).trans
    (ContinuousLinearMap.le_of_opNorm_le _ estimate _)

#print axioms derivative_motion
#print axioms trial_column
#print axioms Coordinates.corrected_columns

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
