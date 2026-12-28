import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Discrepancy on the calibrated graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences ContinuousLinearMap

namespace ScheduledRatio

variable {ν : FlagExponent D.m} {r : Space D.n → ℝ}


private theorem max_distance {N : ℕ} (x y : Space N) (i : Fin N) (ε : ℝ) (pos : 0 ≤ ε)
    (axis : |y i - x i| ≤ (1/2) * ‖y - x‖)
    (rest : ∀ j, j ≠ i → |y j - x j| ≤ ε) : dist y x ≤ ε := by
  have bound : ‖y - x‖ ≤ max ε ((1/2) * ‖y-x‖) := by
    refine (pi_norm_le_iff_of_nonneg (pos.trans (le_max_left _ _))).mpr fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases h : j = i
    · subst j
      exact axis.trans (le_max_right _ _)
    · exact (rest j h).trans (le_max_left _ _)
  rw [dist_eq_norm]
  rcases le_max_iff.mp bound with h | h
  · exact h
  · linarith

/-- Two points on the same calibrated graph lie on the same
ordinary product when both approach the selected samples. The
discrepancy in every other input controls the complete displacement,
including the implicitly determined transverse argument.
Source: `05-elimination.tex:345–378,387–400`. -/
theorem graph_gap (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (positive : 0 < ν)
    {s : ℕ → ℕ} (strict : StrictMono s) {x y : ℕ → Space (D.n+D.k)}
    (left : D.NearSamples s x) (right : D.NearSamples s y)
    (axis : Fin (D.n+D.k))
    (old : ∀ᶠ a in atTop, x a axis = amplitude D ν r (x a))
    (new : ∀ᶠ a in atTop, y a axis = amplitude D ν r (y a)) :
    ∀ᶠ a in atTop, ∀ ε : ℝ, 0 ≤ ε →
      (∀ j, j ≠ axis → |y a j - x a j| ≤ ε) → dist (y a) (x a) ≤ ε := by
  let F := amplitude D ν r
  have decay := form.amplitude_decay formation uncut positive
  have tiny : ∀ᶠ z in D.sourceFilter, ‖fderiv ℝ F z‖ ≤ 1/2 :=
    (decay.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))).mono
      fun _ h => (mem_ball_zero_iff.mp h).le
  obtain ⟨δ, pos, room⟩ := D.source_eventually.mp (uncut.source_inside.and tiny)
  filter_upwards [strict.tendsto_atTop.eventually room, left _ pos, right _ pos, old, new]
    with a on hx hy eq eq' ε hε rest
  have convex : Convex ℝ (D.sourceBall δ (s a)) := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have diff : ∀ z ∈ D.sourceBall δ (s a), DifferentiableAt ℝ F z := fun z hz =>
    (form.amplitude_analytic (D := D) (ν := ν) z (on z hz).1).differentiableAt
  refine max_distance _ _ axis ε hε ?_ rest
  rw [eq, eq', ← Real.norm_eq_abs]
  exact convex.norm_image_sub_le_of_norm_fderiv_le diff (fun z hz => (on z hz).2) hx hy

#print axioms graph_gap

end ScheduledRatio


end Hilbert16.CleanRoom.Route
