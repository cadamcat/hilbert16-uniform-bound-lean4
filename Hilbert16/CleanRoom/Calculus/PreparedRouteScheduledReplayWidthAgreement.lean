import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The trial width and the width at the physical reference -/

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


def referenceWidth (a : ℕ) := D.field.monomial ν (R.reference a)

theorem trial_small : Tendsto R.trialWidth atTop (𝓝 0) :=
  (R.pair.uncut.monomial_zero R.pair.positive).comp R.pair.comparison_limit

theorem width_change (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν) :
    ∀ᶠ a in atTop,
      |R.trialWidth a - R.referenceWidth a| ≤ 1/2 * dist (R.trial a) (R.reference a) := by
  have decay := (X.uncut.monomial_decay formation positive).2
  have tiny : ∀ᶠ z in D.sourceFilter, ‖fderiv ℝ (D.field.monomial ν) z‖ ≤ 1/2 :=
    (decay.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))).mono
      fun _ h => (mem_ball_zero_iff.mp h).le
  obtain ⟨δ, pos, room⟩ := D.source_eventually.mp (X.uncut.source_inside.and tiny)
  have an := D.affineWidth_analytic ν 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at an
  filter_upwards [R.strict.tendsto_atTop.eventually room, R.reference_near _ pos, R.trial_near _ pos,
    R.trial_width] with a on hx hy read
  have convex : Convex ℝ (D.sourceBall δ (R.clock a)) := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have diff : ∀ z ∈ D.sourceBall δ (R.clock a), DifferentiableAt ℝ (D.field.monomial ν) z :=
    fun z hz => (an _ (on z hz).1).differentiableAt
  rw [read, ← Real.norm_eq_abs, dist_eq_norm]
  exact convex.norm_image_sub_le_of_norm_fderiv_le diff (fun z hz => (on z hz).2) hx hy

/-- On the calibrated samples the Taylor error is measured at
the new width. First absorb it in the width comparison, then
transfer any higher accuracy back to the original width.
Source: `05-elimination.tex:295–304,383–400`. -/
theorem calibrated_gap (member : p ∈ E.path)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot w) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    (depth : 1 ≤ target) {ε : ℕ → ℝ}
    (error : ∀ᶠ a in atTop, 0 ≤ ε a ∧ ε a ≤ R.referenceWidth a ∧ R.ReferenceError a (ε a)) :
    Tendsto (fun a => R.trialWidth a / R.referenceWidth a) atTop (𝓝 1) ∧
    ∀ᶠ a in atTop, dist (R.trial a) (R.reference a) ≤ 3^target * R.referenceWidth a ^ target + ε a := by
  have cost := R.trial_displacement member form formation positive calibrated
  have both : ∀ᶠ a in atTop, dist (R.trial a) (R.reference a) ≤ 4 * R.referenceWidth a ∧
      dist (R.trial a) (R.reference a) ≤ 3^target * R.referenceWidth a ^ target + ε a := by
    filter_upwards [error, R.width_change formation positive, cost,
      R.trial_small.eventually (ge_mem_nhds one_pos)] with a h bound pay small
    have pos : 0 < R.trialWidth a := Real.exp_pos _
    have gap := pay _ h.1 h.2.2
    have order := pow_le_of_le_one pos.le small (by omega : target ≠ 0)
    have upper : R.trialWidth a ≤ 3 * R.referenceWidth a := by
      linarith only [gap, order, h.2.1, (abs_le.mp bound).2]
    refine ⟨by linarith only [gap, order, h.2.1, upper], gap.trans (add_le_add ?_ le_rfl)⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ pos.le upper _
  have fixed : ∀ᶠ a in atTop, ∀ i, R.trial a (Fin.natAdd D.n (D.oldFree i)) =
      R.reference a (Fin.natAdd D.n (D.oldFree i)) := (R.trial_near 1 one_pos).mono fun _ h => h.2
  have ratio := (R.reference_near.width_ratio R.strict X.uncut formation positive
    (by norm_num : (0:ℝ) < 4) (both.mono fun _ h => h.1) fixed).2
  exact ⟨ratio.congr' (R.trial_width.mono fun a h => congrArg (· / R.referenceWidth a) h.symm),
    both.mono fun _ h => h.2⟩

#print axioms trial_small
#print axioms width_change
#print axioms calibrated_gap

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
