import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The change of a strict monomial on a transverse segment -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ}
  {x y : ℕ → Space (D.n + D.k)}

/-- On a segment of length bounded by a constant times an
arbitrary positive width, the change in a strict monomial is
negligible compared with that width. The regime clock and the
original free entries are the same at both ends.
Source: `05-elimination.tex:295–304,387–400,818–834`. -/
theorem NearSamples.width_difference (near : D.NearSamples s x) (grows : StrictMono s)
    (other : D.NearSamples s y) (uncut : D.NoCut)
    (formation : Route.ScheduledPreparedFormationOn source) {ν : FlagExponent D.m} (strict : 0 < ν)
    {w : ℕ → ℝ} (positive : ∀ a, 0 < w a) {K : ℝ} (pos : 0 < K)
    (close : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * w a) :
    Tendsto (fun a => (D.field.monomial ν (y a) - D.field.monomial ν (x a)) / w a)
      atTop (𝓝 0) := by
  have derivative := (uncut.monomial_decay formation strict).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / 2 / K
  have hc : 0 < c := div_pos (half_pos hε) pos
  have tiny : ∀ᶠ z in D.sourceFilter, ‖fderiv ℝ (D.field.monomial ν) z‖ ≤ c :=
    (derivative.eventually (ball_mem_nhds _ hc)).mono fun _ h => (mem_ball_zero_iff.mp h).le
  obtain ⟨r, hr, room⟩ := D.source_eventually.mp (uncut.source_inside.and tiny)
  have analytic := D.affineWidth_analytic ν 0 0
  rw [affineWidth_zero] at analytic
  filter_upwards [grows.tendsto_atTop.eventually room, near _ hr, other _ hr, close] with a ha hx hy bound
  let V := D.sourceBall r (s a)
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have diff : ∀ z ∈ V, DifferentiableAt ℝ (D.field.monomial ν) z := fun z hz =>
    (analytic z (ha z hz).1).differentiableAt
  have estimate := convex.norm_image_sub_le_of_norm_fderiv_le diff (fun z hz => (ha z hz).2) hx hy

  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (positive a), div_le_iff₀ (positive a),
    ← Real.norm_eq_abs]
  rw [← dist_eq_norm (y a) (x a)] at estimate
  refine estimate.trans ((mul_le_mul_of_nonneg_left bound hc.le).trans_eq ?_)
  rw [← mul_assoc, show c * K = ε / 2 from div_mul_cancel₀ _ pos.ne']

#print axioms NearSamples.width_difference

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
