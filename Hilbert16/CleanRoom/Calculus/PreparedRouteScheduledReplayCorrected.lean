import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareHit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Selecting the corrected samples and their record bounds -/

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

namespace Coordinates

variable {R} (C : R.Coordinates q d)

theorem nearby_records (fixed : C.Frozen) {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop, ∀ z ∈ ball (0 : Space q × ℝ) (δ a),
      dist (R.complete.map (C.inputAt (R.pair.comparisonPoint a) z)) (R.trial a) ≤ B * ‖z‖ := by
  obtain ⟨L, pos, jets⟩ := R.forward 1
  refine ⟨L, pos, ?_⟩
  filter_upwards [R.pair.comparison_near.on_balls strictMono_id small
    (R.pair.uncut.source_inside.and jets)] with a room z hz
  let x := R.pair.comparisonPoint a
  let y := C.inputAt x z
  let V := ball x (δ a) ∩ frozenSlice R.result.oldFree R.pair.comparisonPoint a
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have short := mem_ball_zero_iff.mp hz
  have left : x ∈ V := ⟨mem_ball_self ((norm_nonneg _).trans_lt short), fun _ => rfl⟩
  have right : y ∈ V := ⟨mem_ball.mpr ((C.jump x z).trans_lt short), fun j => add_eq_left.mpr (fixed z j)⟩
  have diff : ∀ u ∈ V, DifferentiableAt ℝ R.complete.map u := fun u hu =>
    (R.complete.analytic u (room u hu).1).differentiableAt
  have bound : ∀ u ∈ V, ‖fderiv ℝ R.complete.map u‖ ≤ L := by
    intro u hu
    rw [← norm_iteratedFDeriv_one]
    exact (room u hu).2 1 le_rfl le_rfl
  have h := convex.norm_image_sub_le_of_norm_fderiv_le diff bound left right
  rw [← dist_eq_norm, ← dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (C.jump x z) pos.le)

/-- Choose the actual corrected points near the selected
samples of the same history. The complete input and record displacement has the loss
of the local inverse, with a constant from the forward derivative.
Source: `05-elimination.tex:184–229,383–400`. -/
theorem select_hits (fixed : C.Frozen) {N t : ℕ} {K M : ℝ} (constant : 1 ≤ K) (nonneg : 0 ≤ M)
    (inv : ∀ᶠ a in atTop,
      let L := C.jacobian (R.pair.comparisonPoint a)
      L.IsInvertible ∧ ‖L.inverse‖ ≤ K * (R.trialWidth a ^ N)⁻¹)
    (residual : ∀ᶠ a in atTop,
      ‖C.desired a - C.trialSquare a 0‖ ≤ M * R.trialWidth a ^ (N+(N+1)+(t+1))) :
    ∃ (B : ℝ) (y : ℕ → Space (R.result.n+R.result.k)), 0 < B ∧ R.result.NearSamples id y ∧
      ∀ᶠ i in atTop, C.projection (R.complete.map (y i)) = C.desired i ∧
        dist (y i) (R.pair.comparisonPoint i) ≤ 2*K*M * R.trialWidth i ^ ((N+1)+(t+1)) ∧
        dist (R.complete.map (y i)) (R.trial i) ≤ B * (2*K*M * R.trialWidth i ^ ((N+1)+(t+1))) ∧
        (C.jacobian (y i)).IsInvertible ∧
        ‖(C.jacobian (y i)).inverse‖ ≤ 2*K * (R.trialWidth i ^ N)⁻¹ := by
  classical
  have small := R.trial_small.pow (N+1)
  rw [zero_pow (Nat.succ_ne_zero _)] at small
  obtain ⟨B, pos, estimates⟩ := C.nearby_records fixed small
  let good (a : ℕ) (z : Space q × ℝ) : Prop :=
    z ∈ ball (0 : Space q × ℝ) (R.trialWidth a ^ (N+1)) ∧
      C.trialSquare a z = C.desired a ∧ ‖z‖ ≤ 2*K*M * R.trialWidth a ^ ((N+1)+(t+1)) ∧
      (fderiv ℝ (C.trialSquare a) z).IsInvertible ∧
      ‖(fderiv ℝ (C.trialSquare a) z).inverse‖ ≤ 2*K * (R.trialWidth a ^ N)⁻¹
  let z (a : ℕ) := if h : ∃ v, good a v then h.choose else 0
  have holds : ∀ᶠ a in atTop, good a (z a) := by
    filter_upwards [C.hit fixed constant nonneg inv residual] with a ha
    have h : ∃ v, good a v := ha
    simpa only [z, h, dite_true] using h.choose_spec
  let y (a : ℕ) := C.inputAt (R.pair.comparisonPoint a) (z a)
  have close : Tendsto (fun a => dist (y a) (R.pair.comparisonPoint a)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
    exact holds.mono fun a h => (C.jump _ _).trans (mem_ball_zero_iff.mp h.1).le
  have inputs := R.pair.comparison_near.displaced close
    (Eventually.of_forall fun a i => add_eq_left.mpr (fixed (z a) i))
  refine ⟨B, y, pos, inputs, ?_⟩
  filter_upwards [holds, estimates, C.nearby fixed small R.pair.uncut.source_inside] with a ha control on
  obtain ⟨inside, hit, bound, inv⟩ := ha
  have eq : fderiv ℝ (C.trialSquare a) (z a) = C.jacobian (y a) := (C.derivative (on _ inside)).1.fderiv
  rw [eq] at inv
  exact ⟨hit, (C.jump _ _).trans bound, (control _ inside).trans (mul_le_mul_of_nonneg_left bound pos.le), inv⟩

#print axioms nearby_records
#print axioms select_hits

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
