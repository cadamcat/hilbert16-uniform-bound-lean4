import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLocalHit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Correcting the physical square on the same reference clock -/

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

theorem residual (member : p ∈ E.path)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot w) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    {m : ℕ} (depth : m ≤ target) (pos : 1 ≤ m)
    {ε : ℕ → ℝ} {M : ℝ} (nonneg : 0 ≤ M)
    (error : ∀ᶠ a in atTop, 0 ≤ ε a ∧ ε a ≤ R.referenceWidth a ∧ R.ReferenceError a (ε a))
    (bound : ∀ᶠ a in atTop, ε a ≤ M * R.referenceWidth a ^ m) :
    ∀ᶠ a in atTop, ‖C.desired a - C.trialSquare a 0‖ ≤ (1 + M * 2^m) * R.trialWidth a ^ m := by
  have ratio := (R.calibrated_gap member form formation positive calibrated (pos.trans depth) error).1
  have gap := R.trial_displacement member form formation positive calibrated
  filter_upwards [error, bound, gap, R.trial_small.eventually (ge_mem_nhds one_pos),
    ratio.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a h pay localGap tiny near
  have ref : 0 < R.referenceWidth a := Real.exp_pos _
  have wid : 0 < R.trialWidth a := Real.exp_pos _
  have lower := (le_div_iff₀ ref).mp near
  have large : R.referenceWidth a ≤ 2 * R.trialWidth a := by linarith
  refine (C.discrepancy a).trans ((localGap _ h.1 h.2.2).trans ?_)
  rw [add_mul, one_mul, mul_assoc M, ← mul_pow]
  exact add_le_add (pow_le_pow_of_le_one wid.le tiny depth)
    (pay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ref.le large _) nonneg))

/-- Solve the physical equations at a displacement with controlled
power loss. The reference coordinates of the lower chart are those
chosen before the replay, and the original free positions remain
unchanged throughout the correction.
Source: `05-elimination.tex:184–229,383–400`. -/
theorem hit (fixed : C.Frozen) {N t : ℕ} {K M : ℝ} (constant : 1 ≤ K) (nonneg : 0 ≤ M)
    (inv : ∀ᶠ a in atTop,
      let L := C.jacobian (R.pair.comparisonPoint a)
      L.IsInvertible ∧ ‖L.inverse‖ ≤ K * (R.trialWidth a ^ N)⁻¹)
    (residual : ∀ᶠ a in atTop,
      ‖C.desired a - C.trialSquare a 0‖ ≤ M * R.trialWidth a ^ (N+(N+1)+(t+1))) :
    ∀ᶠ a in atTop, ∃ z ∈ ball (0 : Space q × ℝ) (R.trialWidth a ^ (N+1)),
      C.trialSquare a z = C.desired a ∧
        ‖z‖ ≤ 2 * K * M * R.trialWidth a ^ ((N+1)+(t+1)) ∧
        (fderiv ℝ (C.trialSquare a) z).IsInvertible ∧
        ‖(fderiv ℝ (C.trialSquare a) z).inverse‖ ≤ 2*K * (R.trialWidth a ^ N)⁻¹ := by
  have small := R.trial_small.pow (N+1)
  rw [zero_pow (Nat.succ_ne_zero _)] at small
  obtain ⟨L, hL, room⟩ := C.square_room fixed small 2
  refine scheduled_local_hit (N := N) (t := t) (fun _ => Real.exp_pos _) R.trial_small
    C.trialSquare C.desired constant hL nonneg room ?_ residual
  filter_upwards [inv, R.pair.comparison_limit.eventually R.pair.uncut.source_inside] with a h on
  unfold trialSquare
  rw [(C.at_center on).1]
  exact h

#print axioms residual
#print axioms hit

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
