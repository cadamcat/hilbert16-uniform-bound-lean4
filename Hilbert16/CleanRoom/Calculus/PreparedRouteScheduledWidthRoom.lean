import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Separation.InnerBarrierAngle
/-! # The width and its feedback on a full width ball -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay.Calibrated

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w} (U : R.Calibrated)

def radius (a : ℕ) := U.width (R.result.anchors.point a)

theorem radius_pos (a : ℕ) : 0 < U.radius a := U.width_pos _

theorem radius_eq (a : ℕ) : U.radius a = |w (R.clock (R.selected a))| := by
  have signed : w (R.clock (R.selected a)) = lateralSign R.sign * U.radius a := U.exact a
  rw [signed, abs_mul, Hilbert16.Separation.abs_lateralSign, one_mul, abs_of_pos (U.radius_pos a)]

theorem radius_tendsto (zero : Tendsto w atTop (𝓝 0)) : Tendsto U.radius atTop (𝓝 0) := by
  have limit := (zero.comp (R.strict.comp R.grows).tendsto_atTop).abs
  rw [abs_zero] at limit
  exact limit.congr fun a => (U.radius_eq a).symm

theorem derivative_tendsto (uncut : E.NoCut) (formation : ScheduledPreparedFormationOn source) :
    Tendsto (fun x => fderiv ℝ U.width x) R.result.sourceFilter (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have small := R.result.affineWidth_jet R.actualExponent R.constant U.weights
    (R.history.noCut uncut) formation R.actualExponent_positive 1
  simpa only [width, norm_zero, norm_iteratedFDeriv_one] using small.norm

/-- On a ball of radius the sampled width, the independent derivative
is uniformly small, and the ratio to that same sampled width tends to
one. Only original free coordinates are fixed in the ball.
Source: `05-elimination.tex:120–175,233–239,387–400`. -/
theorem width_room (uncut : E.NoCut) (formation : ScheduledPreparedFormationOn source)
    (zero : Tendsto w atTop (𝓝 0)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a in atTop, ∀ x ∈ R.result.sourceBall (U.radius a) a, x ∈ R.result.field.core.realDomain ∧
      ‖fderiv ℝ U.width x‖ ≤ ε ∧ |U.width x / U.radius a - 1| ≤ ε := by
  have small : ∀ᶠ x in R.result.sourceFilter, ‖fderiv ℝ U.width x‖ ≤ ε :=
    ((U.derivative_tendsto uncut formation).eventually (ball_mem_nhds _ pos)).mono
      fun _ h => (mem_ball_zero_iff.mp h).le
  have ready := R.result.source_of_radius (U.radius_tendsto zero)
    ((R.history.noCut uncut).source_inside.and small)
  filter_upwards [ready] with a ha x hx
  let V := R.result.sourceBall (U.radius a) a
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have anchor : R.result.anchors.point a ∈ V := ⟨mem_ball_self (U.radius_pos a), fun _ => rfl⟩
  have diff : ∀ y ∈ V, DifferentiableAt ℝ U.width y := fun y hy =>
    (R.result.affineWidth_analytic _ _ _ y (ha y hy).1).differentiableAt
  have bound := convex.norm_image_sub_le_of_norm_fderiv_le diff (fun y hy => (ha y hy).2) anchor hx
  refine ⟨(ha x hx).1, (ha x hx).2, ?_⟩
  rw [div_sub_one (U.radius_pos a).ne', abs_div, abs_of_pos (U.radius_pos a), div_le_iff₀ (U.radius_pos a),
    ← Real.norm_eq_abs]
  exact bound.trans (mul_le_mul_of_nonneg_left (by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hx.1).le) pos.le)

#print axioms radius_tendsto
#print axioms derivative_tendsto
#print axioms width_room

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay.Calibrated
