import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPromotionReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The size of the calibrated displacement in both substitutions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c)

/-- The selected thickness ratio is bounded at the original
physical point. The width in the denominator of the last bound is
the old width, evaluated on the lower chart.
Source: `05-elimination.tex:387–400,750–767`. -/
theorem close (high : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (R.target (U.selected a)) (R.position.input (E.anchors.point (U.selected a))) ≤
        K * baseWidth E ν l (U.selected a) := by
  obtain ⟨M, pos, near⟩ := R.target_bound high
  have limit := U.input.mul U.ratio
  rw [mul_one] at limit
  have aligned : Tendsto (fun a =>
      scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (U.selected a)) /
        baseWidth E ν l (U.selected a)) atTop (𝓝 c) := by
    refine limit.congr fun a => ?_
    have eq : scheduledSamples U.change.result (R.paired.slot V.widthSlot) a =
        scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (U.selected a)) :=
      (congrArg (R.position.before.slots (R.paired.slot V.widthSlot)).value (U.points a)).trans
        (((U.read a).value _).trans
          (congrArg (C.center.ambient.endpoint.slots V.widthSlot).value (R.project_target _)))
    rw [eq]
    exact div_mul_div_cancel₀ (Real.exp_pos _).ne'
  refine ⟨M * (|c|+1), by positivity, ?_⟩
  filter_upwards [U.strict.tendsto_atTop.eventually near,
    aligned.abs.eventually (ge_mem_nhds (lt_add_one (|c|)))] with a h cap
  have width : 0 < baseWidth E ν l (U.selected a) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  rw [abs_div, abs_of_pos width, div_le_iff₀ width] at cap
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left cap pos.le)

end Fit

namespace PromotionReference

variable {R} (U : R.PromotionReference)
  {Q : ScheduledPromotionReplay U.change.result
    (packetOrdinaryFlag U.change.result.field.core U.change.result.anchors) U.values}
  (Y₀ : Q.Calibrated)

theorem close (high : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (R.target (U.selected a)) (R.position.input (E.anchors.point (U.selected a))) ≤
        K * U.scaled Y₀ (U.selected a) := by
  obtain ⟨M, pos, near⟩ := R.target_bound high
  have hp := U.positive Y₀
  refine ⟨M * U.unitValue Y₀, mul_pos pos hp, ?_⟩
  filter_upwards [U.strict.tendsto_atTop.eventually near] with a h
  rw [scaled, mul_assoc, mul_div_cancel₀ _ hp.ne', U.floor _, V.ambient_width]
  exact h

end PromotionReference

#print axioms Fit.close
#print axioms PromotionReference.close

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
