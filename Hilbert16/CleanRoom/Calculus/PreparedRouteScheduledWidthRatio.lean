import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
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
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Comparing a current monomial at two nearby reference points -/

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

theorem affineWidth_zero (ν : FlagExponent D.m) : D.affineWidth ν 0 0 = D.field.monomial ν := by
  funext z
  simp [affineWidth]

/-- Every strict monomial decays with its derivative, on the full
independent room of the reached chart. -/
theorem NoCut.monomial_decay (uncut : D.NoCut) (formation : Route.ScheduledPreparedFormationOn source)
    {ν : FlagExponent D.m} (strict : 0 < ν) :
    Tendsto (D.field.monomial ν) D.sourceFilter (𝓝 0) ∧
    Tendsto (fun z => fderiv ℝ (D.field.monomial ν) z) D.sourceFilter (𝓝 0) := by
  have decay := D.affineWidth_jet ν 0 0 uncut formation strict
  rw [← affineWidth_zero (D := D) ν]
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_zero, norm_iteratedFDeriv_zero] using (decay 0).norm
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_zero, norm_iteratedFDeriv_one] using (decay 1).norm

/-- If the displacement in the independent coordinates is bounded
by a constant times the width, the new point is still admitted and
the two widths have ratio tending to one. This includes changes in
inserted free values. Source: `05-elimination.tex:295–304,387–400,750–767`. -/
theorem NearSamples.width_ratio (near : D.NearSamples s x) (grows : StrictMono s) (uncut : D.NoCut)
    (formation : Route.ScheduledPreparedFormationOn source) {ν : FlagExponent D.m} (strict : 0 < ν)
    {K : ℝ} (pos : 0 < K)
    (close : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * D.field.monomial ν (x a))
    (fixed : ∀ᶠ a in atTop, ∀ i, y a (Fin.natAdd D.n (D.oldFree i)) = x a (Fin.natAdd D.n (D.oldFree i))) :
    D.NearSamples s y ∧
      Tendsto (fun a => D.field.monomial ν (y a) / D.field.monomial ν (x a)) atTop (𝓝 1) := by
  obtain ⟨decay, derivative⟩ := uncut.monomial_decay formation strict
  have small : Tendsto (fun a => dist (y a) (x a)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) close ?_
    simpa only [mul_zero, Function.comp_apply] using (decay.comp (near.tendsto_source grows)).const_mul K
  have other := near.displaced small fixed
  refine ⟨other, Metric.tendsto_nhds.mpr ?_⟩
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
  have positive : 0 < D.field.monomial ν (x a) := Real.exp_pos _
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Real.dist_eq, div_sub_one positive.ne', abs_div, abs_of_pos positive, div_le_iff₀ positive, ← Real.norm_eq_abs]
  rw [← dist_eq_norm (y a) (x a)] at estimate
  refine estimate.trans ((mul_le_mul_of_nonneg_left bound hc.le).trans_eq ?_)
  rw [← mul_assoc, show c * K = ε / 2 from div_mul_cancel₀ _ pos.ne']

#print axioms NoCut.monomial_decay
#print axioms NearSamples.width_ratio

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
